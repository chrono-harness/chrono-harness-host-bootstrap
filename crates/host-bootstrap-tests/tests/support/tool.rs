#![allow(unexpected_cfgs)]
//! Rust toolchain command fixture for the bootstrap binding tests.
#[cfg(not(verus_keep_ghost))]
use std::{env, path::Path, process::ExitCode};

use vstd::prelude::*;

verus! {
/// The runner fixture emits a literal wire response independently of the input rows.
fn proof_row_reply(case: &str) -> (reply: Option<&'static str>)
    ensures (match reply { Some(s) => Some(s@), None => None }) == (if case@ == "short"@ { Some("[null,false,true]"@) }
        else if case@ == "long"@ { Some("[null,false,true,null,true]"@) }
        else if case@ == "mixed"@ { Some("[null,false,false,true]"@) }
        else { None }),
{
    if case == "short" { Some("[null,false,true]") }
    else if case == "long" { Some("[null,false,true,null,true]") }
    else if case == "mixed" { Some("[null,false,false,true]") }
    else { None }
}
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let invocation = env::args().next().expect("missing fixture invocation");
    let executable = Path::new(&invocation);
    let name = executable.file_name().and_then(|value| value.to_str());
    let arguments: Vec<_> = env::args().skip(1).collect();
    let args: Vec<_> = arguments.iter().map(String::as_str).collect();

    if let Some(log) = env::var_os("COMPONENT_CHECK_CALLS") {
        use std::{fs, io::Write};
        if name == Some("git") {
            assert_eq!(
                &args[..5],
                ["ls-files", "--cached", "--with-tree=HEAD", "-z", "--"]
            );
            assert!(matches!(
                args[5],
                ".chrono-harness/state/native-check" | ".chrono-harness/native-check"
            ));
            std::io::stdout()
                .write_all(&fs::read("tracked").unwrap_or_default())
                .unwrap();
            return ExitCode::SUCCESS;
        }
        let next = fs::read_to_string(&log).unwrap_or_default().lines().count() + 1;
        let row = serde_json::json!({"program":name, "args":arguments,
            "git":env::var("CHRONO_TEST_GIT").ok(),
            "offline":env::var("CARGO_NET_OFFLINE").ok(),
            "path":env::var("PATH").ok(),
            "test_bin":env::var("TEST_BIN").ok(),
            "profile":env::var("PROFILE_BIN").ok(),
            "tmp":env::var_os("TMPDIR").map(std::path::PathBuf::from),
            "target":env::var_os("CARGO_TARGET_DIR").map(std::path::PathBuf::from)});
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(log)
            .unwrap()
            .write_all(format!("{row}\n").as_bytes())
            .unwrap();
        if let Ok(fail) = env::var("SCRATCH_FAILURE") {
            if fail == "disappear" && args.get(1) == Some(&"native") {
                fs::remove_file("chrono-host-bootstrap").unwrap();
            }
            if next == 3 && name == Some("cargo") && fail.starts_with("signal/") {
                let (_, signal, destination) = fail
                    .split_once('/')
                    .and_then(|(kind, tail)| tail.split_once('/').map(|(s, d)| (kind, s, d)))
                    .unwrap();
                let sig = match signal {
                    "term" => libc::SIGTERM,
                    "int" => libc::SIGINT,
                    _ => panic!("unknown signal"),
                };
                fs::write("sender", std::process::id().to_string()).unwrap();
                // Only the test CLI and its mock share this new process group.
                unsafe {
                    let parent = libc::getppid();
                    assert!(parent > 1 && parent == libc::getpgrp());
                    let target = match destination {
                        "parent" => parent,
                        "group" => -parent,
                        "child" => libc::getpid(),
                        _ => panic!("unknown recipient"),
                    };
                    assert_eq!(libc::kill(target, sig), 0);
                }
            }
            if name == Some("rm") {
                assert_eq!(&args[..2], ["-rf", "--"]);
                let result = env::var("CLEANUP_RESULT").unwrap().parse::<u8>().unwrap();
                if result == 0 {
                    fs::remove_dir_all(args[2]).unwrap();
                }
                return result.into();
            }
            if name == Some(fail.as_str()) {
                return 17.into();
            }
            if name == Some("mkdir") && args.first() == Some(&"-p") {
                fs::create_dir_all(args[1]).unwrap();
            }
            if name == Some("mktemp") {
                let scratch = tempfile::Builder::new()
                    .prefix("check-")
                    .rand_bytes(16)
                    .tempdir_in(Path::new(args[1]).parent().unwrap())
                    .unwrap()
                    .keep();
                println!("{}", scratch.display());
            }
        }
        if name == Some("tee") {
            use std::io::Read;
            let mut data = Vec::new();
            std::io::stdin().read_to_end(&mut data).unwrap();
            fs::write(args[0], &data).unwrap();
            std::io::stdout().write_all(&data).unwrap();
            return env::var("TEE_RESULT")
                .unwrap()
                .parse::<u8>()
                .unwrap()
                .into();
        }
        if name == Some("grep") {
            assert_eq!(args[0], "-Fxq");
            let log = fs::read_to_string(args[2]).unwrap();
            return u8::from(!log.lines().any(|line| line == args[1])).into();
        }
        if let (Some(&"test"), Ok(code)) = (args.first(), env::var("CARGO_RESULT")) {
            println!("test first ... ok\ntest other ... ok");
            return code.parse::<u8>().unwrap().into();
        }
        match args.first().copied() {
            Some("metadata") if args.contains(&"--filter-platform") => {
                println!(
                    "{}",
                    serde_json::json!({"packages":[
                    {"source":null,"manifest_path":env::current_dir().unwrap().join("one")},
                    {"source":"registry","manifest_path":"external"}]})
                );
            }
            Some("closure-v1") => {
                let receiver = chrono_bulk::Receiver::from_env("closure-v1", 256 << 20, 256 << 20)
                    .unwrap()
                    .unwrap();
                let request: serde_json::Value =
                    serde_json::from_slice(&receiver.read(std::io::stdin()).unwrap()).unwrap();
                assert_eq!(
                    request["seeds"],
                    serde_json::json!([{"id":"one","node":"file:one","reference":"one","reason":"local Cargo package"}])
                );
                assert_eq!(request["candidate"][0]["from"], "file:one");
                assert_eq!(request["candidate"][1]["from"], "two");
                assert_eq!(request["reachable_only"], false);
                let reply = env::var("CLOSURE_REPLY").unwrap();
                if !reply.is_empty() {
                    receiver
                        .write(std::io::stdout(), format!("{reply}\n").as_bytes())
                        .unwrap();
                }
            }
            Some("compiler-output-v1") => {
                assert_eq!(
                    std::io::read_to_string(std::io::stdin()).unwrap(),
                    "cargo event\n"
                );
                println!("{}", env::var("SELECTED_FILE").unwrap());
            }
            Some("-cn") => {
                assert_eq!(&args[1..3], ["--arg", "path"]);
                println!("{}", serde_json::json!(["/usr/bin/env", args[3]]));
            }
            Some("collect-compiler-proof") if env::var_os("PROOF_REPORT").is_some() => {
                print!("{}", env::var("PROOF_REPORT").unwrap());
            }
            Some("metadata") => println!(
                "{}",
                env::var(if args[4].contains("/t/") {
                    "TEST_METADATA"
                } else {
                    "PRODUCT_METADATA"
                })
                .unwrap()
            ),
            Some("build") => println!("cargo event"),
            Some("select-native-cargo-library") => print!("build/lib with spaces\n\n"),
            _ => {}
        }
        return if env::var("COMPONENT_CHECK_STOP").ok().as_deref()
            == Some(next.to_string().as_str())
        {
            37.into()
        } else {
            ExitCode::SUCCESS
        };
    }
    if let Some(root) = env::var_os("HOSTED_SETUP_MODEL") {
        return mock_hosted_setup(Path::new(&root), name.unwrap(), &args);
    }

    if let Some(root) = env::var_os("CI_BATCH_MODEL") {
        use std::{fs, io::Write, os::unix::fs::symlink};
        let root = Path::new(&root);
        let data = env::var_os("MISE_DATA_DIR");
        if matches!(name, Some("uname" | "curl" | "shasum")) {
            assert!(data.is_some());
            return mock_ci_link(root, name.unwrap(), &args);
        }
        if name == Some("ln") {
            assert_eq!(args[0], "-sfn");
            fs::remove_file(args[2]).unwrap();
            symlink(args[1], args[2]).unwrap();
            return ExitCode::SUCCESS;
        }
        assert_eq!(name, Some("mise"));
        let data = data.unwrap();
        let data = Path::new(&data);
        writeln!(
            fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(root.join("calls"))
                .unwrap(),
            "{}",
            args.join(" ")
        )
        .unwrap();
        fs::write(root.join("data"), data.as_os_str().as_encoded_bytes()).unwrap();
        if env::var("FAIL_BATCH_COMMAND").as_deref() == Ok(args.join(" ").as_str()) {
            eprintln!("batch failure");
            return 23.into();
        }
        match args.as_slice() {
            ["install", ..] => {
                if Path::new("mise.toml").is_file() {
                    fs::copy("mise.toml", root.join("used-recipe")).unwrap();
                }
            }
            ["exec", "--", "rustup", "which", "cargo"] => {
                println!("{}", data.join("cargo").display())
            }
            ["which", tool] => println!("{}", data.join(tool).display()),
            _ => panic!("unknown batch command {args:?}"),
        }
        return ExitCode::SUCCESS;
    }
    if let Some(root) = env::var_os("CI_LINK_TEST") {
        return mock_ci_link(Path::new(&root), name.unwrap(), &args);
    }
    match (name, args.as_slice()) {
        (
            Some("chrono-diagnostics"),
            [
                "cli-events-v1",
                ".",
                "chrono-host-bootstrap",
                "--version",
                _,
            ],
        ) => {
            use std::io::{Read, Write};
            let mut stdout = std::io::stdout().lock();
            stdout.write_all(b"{\"ready\":true}\n").unwrap();
            stdout.flush().unwrap();
            let mut events = String::new();
            std::io::stdin().read_to_string(&mut events).unwrap();
            std::fs::write("completed", &events).unwrap();
            return ExitCode::from(1);
        }
        (
            Some("git"),
            [
                "ls-files",
                "--cached",
                "--with-tree=HEAD",
                "-z",
                "--",
                "target/native-checks",
            ],
        ) => {
            use std::io::Write;
            std::io::stdout()
                .write_all(&std::fs::read("tracked").unwrap_or_default())
                .unwrap();
        }
        (Some("fixture-compiler-query"), ["proof-rows"]) => {
            use chrono_host_bootstrap::compiler::{OutputContract, proof_rows};
            let contract = OutputContract {
                version: "fixture-version".into(),
                commit: "fixture-commit".into(),
            };
            let result = proof_rows(&contract, &["cargo λ", "proof", "proof", "ordinary"]);
            println!("{}", serde_json::to_string(&result).unwrap());
        }
        (Some("fixture-compiler-query"), [case]) => {
            let input = if case.starts_with("closed-") {
                serde_json::json!("x".repeat(8 * 1024 * 1024))
            } else {
                serde_json::json!({"source": "λ"})
            };
            let result = chrono_host_bootstrap::compiler::compiler::<bool>(input);
            println!("{}", serde_json::to_string(&result).unwrap());
        }
        (Some("chrono-harness"), ["compiler-output-v1"]) => {
            use std::io::{Read, Write};
            let case = env::var("COMPILER_FIXTURE_CASE").unwrap();
            if !case.starts_with("closed-") {
                let receiver =
                    chrono_bulk::Receiver::from_env("compiler-output-v1", 256 << 20, 256 << 20)
                        .unwrap()
                        .unwrap();
                let mut request = Vec::new();
                std::io::stdin().read_to_end(&mut request).unwrap();
                std::fs::write("request", receiver.read(&request[..]).unwrap()).unwrap();
            }
            let (status, stdout, stderr): (u8, &[u8], &[u8]) = match case.as_str() {
                "ok" | "closed-ok" => (0, b"true", b"ignored"),
                "bad-json" | "closed-bad-json" => (0, b"{", b"ignored"),
                "diagnostic" | "closed-diagnostic" => (17, b"true", "diagnostic λ\n\n".as_bytes()),
                "closed-status" | "status" => (17, b"{", b""),
                "closed-invalid-utf8" | "invalid-utf8" => (17, b"true", &[0xff]),
                "newlines" => (17, b"true", b"\n\n"),
                other => match proof_row_reply(other) {
                    Some(text) => (0, text.as_bytes(), b""),
                    None => return ExitCode::from(99),
                },
            };
            std::io::stdout().write_all(stdout).unwrap();
            std::io::stderr().write_all(stderr).unwrap();
            std::fs::write("completed", std::process::id().to_string()).unwrap();
            return ExitCode::from(status);
        }
        (Some("fixture-native"), [outcome]) => {
            let scratch = std::env::var_os("CHRONO_NATIVE_SCRATCH").expect("missing scratch");
            std::fs::write(Path::new(&scratch).join("object"), b"compiled").unwrap();
            return ExitCode::from(outcome.parse::<u8>().expect("invalid fixture exit"));
        }
        (Some("rustup"), ["which", "--toolchain", "1.95.0", tool @ ("cargo" | "rustc")]) => {
            println!("{}", executable.with_file_name(tool).display());
        }
        (Some(tool @ ("cargo" | "rustc")), ["--version"])
            if env::var("RUSTUP_TOOLCHAIN").as_deref() == Ok("1.95.0") =>
        {
            if let Some(path) = env::var_os("TEST_REPLACE") {
                std::fs::rename(path, executable).unwrap();
            }
            if env::var_os("TEST_FAIL").is_some() {
                eprintln!("probe unavailable");
                return ExitCode::from(17);
            }
            println!(
                "{tool} {}",
                env::var("TEST_VERSION").unwrap_or("1.95.0 (fixture)".into())
            );
        }
        _ => return ExitCode::from(99),
    }
    ExitCode::SUCCESS
}

#[cfg(not(verus_keep_ghost))]
fn mock_ci_link(root: &Path, program: &str, args: &[&str]) -> ExitCode {
    use std::{fs, io::Write, os::unix::fs::symlink};
    let mut log = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(root.join("calls"))
        .unwrap();
    writeln!(log, "{} {}", program, args.join(" ")).unwrap();
    let store = root.join("manager store");
    match (program, args) {
        ("uname", ["-s"]) => println!("{}", env::var("MOCK_SYSTEM").unwrap()),
        ("uname", ["-m"]) => println!("{}", env::var("MOCK_MACHINE").unwrap()),
        (
            "curl",
            [
                "--fail",
                "--silent",
                "--show-error",
                "--location",
                _,
                "--output",
                path,
            ],
        )
        | ("curl", ["-fsSL", _, "-o", path]) => {
            fs::copy(env::current_exe().unwrap(), path).unwrap();
            return env::var("MOCK_CURL_STATUS")
                .unwrap()
                .parse::<u8>()
                .unwrap()
                .into();
        }
        ("shasum", ["-a", "256", "-c", "-"]) => {
            use std::io::Read;
            let mut input = String::new();
            std::io::stdin().read_to_string(&mut input).unwrap();
            write!(log, "checksum {input}").unwrap();
            let code = env::var("MOCK_DIGEST_STATUS")
                .unwrap()
                .parse::<u8>()
                .unwrap();
            if code == 0 {
                println!("mise: OK");
            } else {
                eprintln!("checksum failure");
            }
            return code.into();
        }
        ("mkdir", ["-p", path]) => fs::create_dir_all(path).unwrap(),
        ("ln", ["-sfn", target, path]) => {
            if Path::new(path).is_symlink() {
                fs::remove_file(path).unwrap();
            }
            symlink(target, path).unwrap();
        }
        ("dirname", [path]) => println!("{}", Path::new(path).parent().unwrap().display()),
        ("mise", ["which", tool]) if *tool == "existing" || store.join(tool).exists() => {
            println!("{}\n", store.join(tool).display());
        }
        ("mise", ["which", _]) => {
            eprintln!("cache miss");
            return 1.into();
        }
        ("mise", ["install", "http:refused"]) => {
            eprintln!("install refused");
            return 23.into();
        }
        ("mise", ["install", "http:missing"]) => {
            fs::create_dir_all(&store).unwrap();
            fs::write(store.join("missing"), "").unwrap();
        }
        _ => panic!("unexpected {program} {args:?}"),
    }
    ExitCode::SUCCESS
}

#[cfg(not(verus_keep_ghost))]
fn mock_hosted_setup(root: &Path, program: &str, args: &[&str]) -> ExitCode {
    use std::{
        fs,
        io::{Read, Write},
        os::unix::fs::{PermissionsExt, symlink},
    };
    let call = format!("{program} {}", args.join(" "));
    writeln!(
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(root.join("calls"))
            .unwrap(),
        "{call}"
    )
    .unwrap();
    if env::var("HOSTED_FAIL").as_deref() == Ok(&call) {
        eprintln!("fixture rejected {call}");
        return 42.into();
    }
    let darwin = env::var("HOSTED_PLATFORM").as_deref() == Ok("macos");
    if let Some(status) = env::var_os("HOSTED_RUST_ARCHIVE")
        .and_then(|_| mock_rust_archive(root, program, args, darwin))
    {
        return status;
    }
    match (program, args) {
        ("mktemp", ["-d", template]) => {
            assert_eq!(Path::new(template), root.join("chrono-mise.XXXXXXXX"));
            let directory = tempfile::Builder::new()
                .prefix("chrono-mise.")
                .tempdir_in(root)
                .unwrap()
                .keep();
            println!("{}", directory.display());
        }
        ("sh", [".chrono-harness/install-tools.sh"]) => {
            let path = env::var_os("PATH").unwrap();
            let staged = env::split_paths(&path).next().unwrap();
            assert_eq!(staged.parent(), Some(root));
            assert!(staged.join("mise").is_file());
            println!("host installed");
        }
        ("mkdir", ["-p", "-m", "700", dir]) | ("mkdir", ["-p", dir]) => {
            fs::create_dir_all(dir).unwrap()
        }
        ("uname", ["-s"]) => println!("{}", if darwin { "Darwin" } else { "Linux" }),
        ("uname", ["-m"]) => println!("{}", if darwin { "arm64" } else { "x86_64" }),
        (
            "jq",
            [
                "-er",
                "--arg",
                "platform",
                platform,
                ".platforms[$platform]",
                ".chrono-harness/config.json",
            ],
        ) => {
            assert_eq!(
                *platform,
                if darwin {
                    "macos-aarch64"
                } else {
                    "linux-x86_64"
                }
            );
            println!("host-config.json");
        }
        (
            "jq",
            [
                "-r",
                r#".tools[].id | select(. == "uv")"#,
                "host-config.json",
            ],
        ) => {
            if env::var_os("HOSTED_NO_UV").is_none() {
                println!("uv");
            }
        }
        ("pipx", ["install", "--force", "uv"]) => println!("uv installed"),
        ("pipx", ["environment", "--value", "PIPX_BIN_DIR"]) => println!("/pipx/tools"),
        ("dpkg-query", ["-W", "-f=${Version}", "local-query"]) => {
            println!("{}", env::var("HOSTED_PACKAGE").as_deref().unwrap_or("9.1"));
        }
        (
            "sudo",
            [
                "apt-get",
                "-o",
                list,
                "-o",
                "Dir::Etc::sourceparts=-",
                "-o",
                "APT::Get::List-Cleanup=false",
                "-o",
                "Acquire::Retries=2",
                tail @ ..,
            ],
        ) => {
            let file = list.strip_prefix("Dir::Etc::sourcelist=").unwrap();
            assert_eq!(
                fs::read(file).unwrap(),
                b"first apt source\nsecond apt source\n"
            );
            assert!(
                tail == ["update"]
                    || tail
                        == [
                            "install",
                            "--yes",
                            "--no-remove",
                            "--no-install-recommends",
                            "local-install=9.1"
                        ]
            );
        }
        (
            "curl",
            [
                "--fail",
                "--silent",
                "--show-error",
                "--location",
                url,
                "--output",
                target,
            ],
        ) => {
            let asset = if darwin { "macos-arm64" } else { "linux-x64" };
            assert_eq!(
                *url,
                format!(
                    "https://github.com/jdx/mise/releases/download/v2026.11.12/mise-v2026.11.12-{asset}"
                )
            );
            // Install a fresh executable inode on each mock download. macOS may
            // terminate a second execution of a file overwritten after launch.
            let parent = Path::new(target).parent().unwrap();
            let staged = tempfile::NamedTempFile::new_in(parent).unwrap();
            fs::copy(env::current_exe().unwrap(), staged.path()).unwrap();
            staged.persist(target).unwrap();
        }
        ("shasum", ["-a", "256", "-c", "-"]) => {
            let mut line = String::new();
            std::io::stdin().read_to_string(&mut line).unwrap();
            let digest = if darwin {
                "87b2bd5a1b88a612ee8856df23499404b115870b5a8a8e008763c7cd51c8d412"
            } else {
                "9c12c24f5eac6b6357e5265e2629166cc3005459037f5d747680a99e375ff2ab"
            };
            assert_eq!(line, format!("{digest}  mise\n"));
            println!("mise: OK");
        }
        ("chmod", ["700", path]) => {
            fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap()
        }
        ("mise", ["trust"]) => {
            assert!(
                env::var("PATH")
                    .unwrap()
                    .starts_with(root.join("chrono-mise").to_str().unwrap())
            );
        }
        (
            "jq",
            [
                "-er",
                r#".tools[].program | select(startswith(".chrono-harness/bin/"))"#,
                "host-config.json",
            ],
        ) => println!(".chrono-harness/bin/mise\n.chrono-harness/bin/registered"),
        (
            "jq",
            [
                "-e",
                r#".policy.execution_diagnostics == "chrono-log-stderr/v1""#,
                ".chrono-harness/ci/check.json",
            ],
        ) => return 0.into(),
        (
            "mise",
            [
                "install",
                "rust",
                "http:registered",
                "http:chrono-diagnostics",
            ],
        ) => (),
        ("mise", ["which", tool @ ("registered" | "chrono-diagnostics")]) => {
            println!("/tools/{tool}")
        }
        ("mise", ["bin-paths"]) => println!("/tools"),
        ("ln", ["-sfn", from, to]) => {
            if Path::new(to).is_symlink() {
                fs::remove_file(to).unwrap();
            }
            symlink(from, to).unwrap();
        }
        ("readlink", [link]) => {
            if let Ok(target) = fs::read_link(link) {
                println!("{}", target.display());
            } else {
                return 1.into();
            }
        }
        ("chrono-instructions", ["rules", "--host-root", "."]) => {
            println!("discard this rules result")
        }
        ("chrono-pr", ["pr-reminders"]) => println!("reminders"),
        (
            "chrono-ci",
            [
                "verify",
                "--host-root",
                ".",
                "--config",
                ".chrono-harness/ci/github.json",
            ],
        ) => println!("verified"),
        _ => panic!("unexpected external tool {call}"),
    }
    ExitCode::SUCCESS
}

#[cfg(not(verus_keep_ghost))]
fn mock_rust_archive(root: &Path, program: &str, args: &[&str], darwin: bool) -> Option<ExitCode> {
    use sha2::{Digest, Sha256};
    use std::{fs, path::PathBuf};
    const CONTENT: &[u8] = b"synthetic archive payload";
    const STD_CONTENT: &[u8] = b"synthetic standard library archive";
    const CARGO_CONTENT: &[u8] = b"synthetic Cargo archive";
    const BASE: &str = "https://static.rust-lang.org/dist/";
    const MANIFEST: &str = "https://static.rust-lang.org/dist/channel-rust-1.2.3.toml";
    let target = if darwin {
        "aarch64-apple-darwin"
    } else {
        "x86_64-unknown-linux-gnu"
    };
    let digest_bytes = |bytes: &[u8]| -> String {
        Sha256::digest(bytes)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    };
    let digest = digest_bytes(CONTENT);
    let url = format!("{BASE}fixture-{target}.tar.xz");
    let mode = env::var("HOSTED_RUST_ARCHIVE");
    let three = matches!(mode.as_deref(), Ok("three" | "three-missing-checksum"));
    let std_url = format!("{BASE}fixture-std-{target}.tar.xz");
    let cargo_url = format!("{BASE}fixture-cargo-{target}.tar.xz");
    match (program, args) {
        ("mise", ["ls", "--current", "--json", "rust"]) => {
            println!(
                "{}",
                serde_json::json!([{"requested_version":"1.2.3","version":"1.2.3","source":{"path":root.join("mise.toml")}}])
            );
        }
        ("mise", ["config", "get", "--file", path, "tools.rust.profile"]) => {
            assert_eq!(Path::new(path), root.join("mise.toml"));
            println!("minimal");
        }
        (
            "curl",
            [
                "--fail",
                "--silent",
                "--show-error",
                "--proto",
                "=https",
                "--tlsv1.2",
                "--max-time",
                "60",
                "--max-filesize",
                "4194304",
                "--output",
                output,
                request,
            ],
        ) => {
            let manifest = if three {
                let std_checksum = if mode.as_deref() == Ok("three-missing-checksum") {
                    String::new()
                } else {
                    format!("xz_hash = \"{}\"\n", digest_bytes(STD_CONTENT))
                };
                let cargo_digest = digest_bytes(CARGO_CONTENT);
                format!(
                    "manifest-version = \"2\"\n[profiles]\nminimal = [\"rustc\", \"absent\", \"rust-std\", \"cargo\"]\n\
                     [pkg.rust.target.{target}]\navailable = true\n\
                     components = [{{ pkg = \"cargo\", target = \"{target}\" }}, {{ pkg = \"rust-std\", target = \"{target}\" }}, {{ pkg = \"rustc\", target = \"{target}\" }}]\n\
                     extensions = [{{ pkg = \"rustc\", target = \"*\" }}]\n\
                     [pkg.rustc.target.{target}]\navailable = true\nxz_hash = \"{digest}\"\nxz_url = \"{url}\"\n\
                     [pkg.rust-std.target.{target}]\navailable = true\n{std_checksum}xz_url = \"{std_url}\"\n\
                     [pkg.cargo.target.{target}]\navailable = true\nxz_hash = \"{cargo_digest}\"\nxz_url = \"{cargo_url}\"\n"
                )
            } else {
                format!(
                    "manifest-version = \"2\"\n[profiles]\nminimal = [\"rustc\"]\n\
                     [pkg.rust.target.{target}]\navailable = true\n\
                     extensions = [{{ pkg = \"rustc\", target = \"wrong-target\" }}, {{ pkg = \"rustc\", target = \"{target}\" }}]\n\
                     [pkg.rustc.target.{target}]\navailable = true\nxz_hash = \"{digest}\"\nxz_url = \"{url}\"\n"
                )
            };
            if *request == MANIFEST {
                fs::write(output, manifest).unwrap();
            } else {
                assert_eq!(*request, format!("{MANIFEST}.sha256"));
                let digest = if env::var_os("HOSTED_BAD_RUST_MANIFEST").is_some() {
                    "0".repeat(64)
                } else {
                    digest_bytes(manifest.as_bytes())
                };
                fs::write(output, format!("{digest}  channel.toml\n")).unwrap();
            }
        }
        (
            "curl",
            [
                "--fail",
                "--location",
                "--silent",
                "--show-error",
                "--proto",
                "=https",
                "--tlsv1.2",
                "--header",
                "Accept: application/octet-stream",
                "--dump-header",
                _,
                "--output",
                output,
                request,
            ],
        ) => {
            if three && *request == std_url {
                eprintln!("fixture could not download the standard library archive");
                return Some(47.into());
            }
            let contents = if three && *request == cargo_url {
                CARGO_CONTENT
            } else {
                assert_eq!(*request, url);
                CONTENT
            };
            fs::write(output, contents).unwrap();
        }
        (
            "mise",
            [
                "install",
                "rust",
                "http:registered",
                "http:chrono-diagnostics",
            ],
        ) => {
            assert!(
                !three,
                "mise install ran after the fixture's archive failure"
            );
            let home = PathBuf::from(env::var_os("RUSTUP_HOME").unwrap());
            let archive = home.join("downloads").join(digest);
            assert_eq!(fs::read(&archive).unwrap(), CONTENT);
            fs::remove_file(archive).unwrap();
        }
        _ => return None,
    }
    Some(ExitCode::SUCCESS)
}
