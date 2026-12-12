//! Independent checks for the host's original installation command.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (status == 0 && complete && checksum && installed_verus && overrides)))]
fn platform_accepted(
    status: i32,
    complete: bool,
    checksum: bool,
    installed_verus: bool,
    overrides: bool,
) -> bool {
    status == 0 && complete && checksum && installed_verus && overrides
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (status != 0 && !observed)))]
fn failed_before(status: i32, observed: bool) -> bool {
    status != 0 && !observed
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (status == 0 && !downloaded)))]
fn local_accepted(status: i32, downloaded: bool) -> bool {
    status == 0 && !downloaded
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{failed_before, local_accepted, platform_accepted};
    use std::{
        env,
        ffi::{OsStr, OsString},
        fs,
        io::{self, Read, Write},
        os::unix::{
            fs::{DirBuilderExt, PermissionsExt, symlink},
            process::ExitStatusExt,
        },
        path::{Path, PathBuf},
        process::{Command, ExitCode},
        sync::atomic::{AtomicUsize, Ordering},
    };

    const TOOLS: &[(&str, &str)] = &[
        ("chrono-harness", "CHRONO_CI_HARNESS_EXECUTABLE"),
        ("chrono-worktree", "CHRONO_CI_WORKTREE_EXECUTABLE"),
        ("chrono-diagnostics", "CHRONO_CI_DIAGNOSTICS_EXECUTABLE"),
        ("chrono-ci", "CHRONO_CI_EXECUTABLE"),
        ("chrono-judge-ci", "CHRONO_CI_JUDGE_CI_EXECUTABLE"),
        ("chrono-judge-routes", "CHRONO_CI_JUDGE_ROUTES_EXECUTABLE"),
        (
            "chrono-judge-registration",
            "CHRONO_CI_JUDGE_REGISTRATION_EXECUTABLE",
        ),
        (
            "chrono-judge-projects",
            "CHRONO_CI_JUDGE_PROJECTS_EXECUTABLE",
        ),
        ("chrono-judge-filemap", "CHRONO_CI_JUDGE_FILEMAP_EXECUTABLE"),
        (
            "chrono-host-bootstrap",
            "CHRONO_CI_HOST_BOOTSTRAP_EXECUTABLE",
        ),
        ("verus", ""),
        ("chrono-inputs", ""),
        ("chrono-judge-cost", ""),
        ("chrono-judge-mixed", ""),
        ("chrono-judge-workflow", ""),
    ];
    const MOCKS: &[&str] = &[
        "uname", "curl", "shasum", "mktemp", "rm", "chmod", "mkdir", "ln", "dirname",
    ];
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn mock(name: &str, args: &[String]) -> Result<u8> {
        let mut log = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(env::var_os("CALLS").ok_or("missing CALLS")?)?;
        writeln!(log, "{} {}", name, args.join(" "))?;
        let last = || args.last().map(Path::new).ok_or("missing path");
        match name {
            "uname" => println!(
                "{}",
                env::var(if args[0] == "-s" { "SYSTEM" } else { "MACHINE" })?
            ),
            "curl" => {
                fs::copy(env::var_os("MANAGER").ok_or("missing MANAGER")?, last()?)?;
            }
            "shasum" => {
                let mut line = String::new();
                io::stdin().read_to_string(&mut line)?;
                writeln!(log, "checksum {}", line.trim_end())?;
                return Ok(env::var("DIGEST_EXIT")?.parse()?);
            }
            "mktemp" => {
                let path = scratch(last()?.parent().ok_or("missing parent")?, "bootstrap-mise.")?;
                println!("{}", path.display());
            }
            "rm" => fs::remove_dir_all(last()?)?,
            "chmod" => fs::set_permissions(
                last()?,
                fs::Permissions::from_mode(u32::from_str_radix(&args[0], 8)?),
            )?,
            "mkdir" => fs::create_dir_all(last()?)?,
            "ln" => {
                let path = last()?;
                if path.is_symlink() {
                    fs::remove_file(path)?;
                }
                symlink(&args[args.len() - 2], path)?;
            }
            "dirname" => println!("{}", last()?.parent().ok_or("missing parent")?.display()),
            "mise" => {
                let store = PathBuf::from(env::var_os("STORE").ok_or("missing STORE")?);
                match args
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>()
                    .as_slice()
                {
                    ["which", tool] => {
                        let path = store.join(tool);
                        if !path.is_file() {
                            return Ok(1);
                        }
                        println!("{}", path.display());
                    }
                    ["install", tool] => {
                        fs::File::create(store.join(tool.strip_prefix("http:").unwrap_or(tool)))?;
                    }
                    _ => return Err(format!("unexpected mise arguments: {args:?}").into()),
                }
            }
            _ => return Err(format!("unexpected command: {name}").into()),
        }
        Ok(0)
    }

    fn scratch(parent: &Path, prefix: &str) -> io::Result<PathBuf> {
        static SEQUENCE: AtomicUsize = AtomicUsize::new(0);
        loop {
            let index = SEQUENCE.fetch_add(1, Ordering::Relaxed);
            let path = parent.join(format!("{prefix}{}-{index}", std::process::id()));
            match fs::DirBuilder::new().mode(0o700).create(&path) {
                Ok(()) => return Ok(path),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
    }

    struct Output {
        code: i32,
        calls: String,
        stderr: String,
    }

    fn observe(
        entry: &Path,
        installed: bool,
        hosted: bool,
        system: &str,
        machine: &str,
        digest_ok: bool,
    ) -> Result<Output> {
        let root = scratch(&env::temp_dir().canonicalize()?, "bootstrap-contract.")?;
        let result = observe_in(&root, entry, installed, hosted, system, machine, digest_ok);
        fs::remove_dir_all(&root)?;
        result
    }

    fn observe_in(
        root: &Path,
        entry: &Path,
        installed: bool,
        hosted: bool,
        system: &str,
        machine: &str,
        digest_ok: bool,
    ) -> Result<Output> {
        let commands = root.join("commands");
        let store = root.join("tools");
        let calls = root.join("calls");
        fs::create_dir(&commands)?;
        fs::create_dir(&store)?;
        fs::write(&calls, b"")?;
        let executable = env::current_exe()?;
        for name in MOCKS {
            symlink(&executable, commands.join(name))?;
        }
        if installed {
            symlink(&executable, commands.join("mise"))?;
        }
        let mut cmd = Command::new("/bin/sh");
        cmd.arg(entry)
            .current_dir(root)
            .env_clear()
            .env("PATH", commands)
            .env("STORE", &store)
            .env("CALLS", &calls)
            .env("MANAGER", executable)
            .env("GITHUB_ACTIONS", if hosted { "true" } else { "" })
            .env("RUNNER_TEMP", root)
            .env("SYSTEM", system)
            .env("MACHINE", machine)
            .env("DIGEST_EXIT", if digest_ok { "0" } else { "1" });
        let mut expected = Vec::new();
        for &(name, variable) in TOOLS {
            let path = if hosted && !variable.is_empty() {
                let directory = root.join(format!("chrono-component.{name}"));
                fs::create_dir(&directory)?;
                let path = directory.join(name);
                fs::write(&path, b"")?;
                fs::set_permissions(&path, fs::Permissions::from_mode(0o700))?;
                cmd.env(variable, &path);
                path
            } else {
                store.join(name)
            };
            expected.push((name, path));
        }
        let check_links = || -> Result<()> {
            let links = root.join(".chrono-harness/bin");
            if fs::read_dir(&links)?.count() != expected.len() {
                return Err("installer produced a different tool set".into());
            }
            for (name, target) in &expected {
                if fs::canonicalize(links.join(name))? != *target {
                    return Err(format!("incorrect link for {name}").into());
                }
            }
            Ok(())
        };
        let output = cmd.output()?;
        let code = output
            .status
            .code()
            .unwrap_or_else(|| 128 + output.status.signal().unwrap_or(1));
        if output.status.success() {
            check_links()?;
            let again = cmd.output()?;
            if !again.status.success() {
                return Err(format!("reinstall failed: {again:?}").into());
            }
            check_links()?;
        } else if root.join(".chrono-harness/bin").exists() {
            return Err("failed first install left tool links".into());
        }
        if fs::read_dir(root)?.filter_map(|row| row.ok()).any(|row| {
            row.file_name()
                .as_encoded_bytes()
                .starts_with(b"bootstrap-mise.")
        }) {
            return Err("temporary manager survived installation".into());
        }
        Ok(Output {
            code,
            calls: fs::read_to_string(calls)?,
            stderr: String::from_utf8(output.stderr)?,
        })
    }

    fn verify(entry: &Path, name: &str) -> Result<()> {
        let entry = entry.canonicalize()?;
        match name {
            "test_available_manager_and_missing_local_manager" => {
                let existing = observe(&entry, true, false, "Linux", "x86_64", true)?;
                if !local_accepted(existing.code, existing.calls.contains("curl ")) {
                    return Err(format!(
                        "existing manager: status {}: {}",
                        existing.code, existing.stderr
                    )
                    .into());
                }
                let absent = observe(&entry, false, false, "Linux", "x86_64", true)?;
                if !failed_before(absent.code, !absent.calls.is_empty()) {
                    return Err("absent local manager accepted".into());
                }
            }
            "test_two_registered_platforms_and_digest_failure" => {
                for (os, arch, asset, digest) in [
                    (
                        "Darwin",
                        "arm64",
                        "macos-arm64",
                        "87b2bd5a1b88a612ee8856df23499404b115870b5a8a8e008763c7cd51c8d412",
                    ),
                    (
                        "Linux",
                        "x86_64",
                        "linux-x64",
                        "9c12c24f5eac6b6357e5265e2629166cc3005459037f5d747680a99e375ff2ab",
                    ),
                ] {
                    let result = observe(&entry, false, true, os, arch, true)?;
                    let overrides = TOOLS.iter().all(|(tool, variable)| {
                        variable.is_empty()
                            || !result.calls.contains(&format!("mise which {tool}\n"))
                    });
                    if !platform_accepted(
                        result.code,
                        result.calls.contains(&format!("mise-v2026.11.12-{asset}")),
                        result.calls.contains(&format!("checksum {digest}  mise")),
                        result.calls.contains("mise install http:verus"),
                        overrides,
                    ) {
                        return Err(format!(
                            "platform {os}/{arch}: code {}: {}",
                            result.code, result.stderr
                        )
                        .into());
                    }
                }
                let bad = observe(&entry, false, true, "Linux", "x86_64", false)?;
                if !failed_before(bad.code, bad.calls.contains("mise which")) {
                    return Err("digest failure did not precede installation".into());
                }
                let unknown = observe(&entry, false, true, "Linux", "unsupported", true)?;
                if !unknown.stderr.contains("Unsupported runner platform")
                    || unknown.calls.contains("curl ")
                {
                    return Err("unsupported runner downloaded manager".into());
                }
            }
            _ => return Err(format!("unknown installer test: {name}").into()),
        }
        Ok(())
    }

    fn run() -> Result<u8> {
        let invocation = env::args_os().next().ok_or("missing program name")?;
        let name = Path::new(&invocation)
            .file_name()
            .and_then(OsStr::to_str)
            .ok_or("missing name")?;
        let args: Vec<OsString> = env::args_os().skip(1).collect();
        if MOCKS.contains(&name) || name == "mise" {
            return mock(
                name,
                &args
                    .iter()
                    .map(|v| v.to_string_lossy().into_owned())
                    .collect::<Vec<_>>(),
            );
        }
        let [entry, case] = args.as_slice() else {
            return Err("expected installer path and test name".into());
        };
        verify(Path::new(entry), case.to_str().ok_or("invalid case name")?)?;
        Ok(0)
    }

    pub(super) fn entry() -> ExitCode {
        match run() {
            Ok(status) => ExitCode::from(status),
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }
}
#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    native::entry()
}
