//! Batch mise installation and storage admission for hosts that publish links after all installations.
use vstd::prelude::*;

verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Store { Override, Mise, Xdg, Home }
pub fn store_source(custom: bool, mise: bool, xdg: bool) -> (source: Store)
    ensures source == if custom { Store::Override } else if mise { Store::Mise }
        else if xdg { Store::Xdg } else { Store::Home },
{
    if custom { Store::Override } else if mise { Store::Mise }
    else if xdg { Store::Xdg } else { Store::Home }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Link { Keep, Replace, Create, Reject }
pub fn binding(link: bool, same: bool, occupied: bool) -> (action: Link)
    ensures action == if link { if same { Link::Keep } else { Link::Replace } }
        else if occupied { Link::Reject } else { Link::Create },
{
    if link { if same { Link::Keep } else { Link::Replace } }
    else if occupied { Link::Reject } else { Link::Create }
}

/// A refresh is valid only when no existing query or fragment follows the release path.
pub fn plain_asset(path: &[u8]) -> (plain: bool)
    ensures plain == (forall|i: int| 0 <= i < path.len() ==> path@[i] != 63 && path@[i] != 35),
{
    let mut i = 0;
    while i < path.len()
        invariant i <= path.len(), forall|j: int| 0 <= j < i ==> path@[j] != 63 && path@[j] != 35,
        decreases path.len() - i,
    {
        if path[i] == 63 || path[i] == 35 { return false; }
        i += 1;
    }
    true
}

pub fn install_rust(hosted: bool, requested: bool) -> (enabled: bool)
    ensures enabled == (!hosted || requested),
{ !hosted || requested }
}

#[cfg(not(verus_keep_ghost))]
pub use native::install;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{Link, Store, binding, install_rust, plain_asset, store_source};
    use crate::{
        template::{command_path_end, component_path, with_ci_manager},
        verified_bindings::{ci_storage, native_policy::shell_exit},
    };
    use serde::Deserialize;
    use std::{
        collections::{HashSet, VecDeque},
        env,
        ffi::{OsStr, OsString},
        fs, io,
        os::unix::{
            ffi::{OsStrExt, OsStringExt},
            fs::symlink,
            process::ExitStatusExt,
        },
        path::{Component, Path, PathBuf},
        process::{Command, Stdio},
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        storage_override: String,
        stage_prefix: String,
        recipe: PathBuf,
        tools: Vec<String>,
        components: Vec<(String, String)>,
    }

    fn variable_name(name: &str) -> bool {
        let mut bytes = name.bytes();
        bytes
            .next()
            .is_some_and(|b| b == b'_' || b.is_ascii_alphabetic())
            && bytes.all(|b| b == b'_' || b.is_ascii_alphanumeric())
    }

    fn nonempty(name: &str) -> Option<OsString> {
        env::var_os(name).filter(|v| !v.is_empty())
    }

    fn with_suffix(mut base: OsString, suffix: &str) -> PathBuf {
        base.push(suffix);
        PathBuf::from(base)
    }

    fn data_directory(name: &str) -> Result<PathBuf, String> {
        let custom = nonempty(name);
        let mise = nonempty("MISE_DATA_DIR");
        let xdg = nonempty("XDG_DATA_HOME");
        Ok(
            match store_source(custom.is_some(), mise.is_some(), xdg.is_some()) {
                Store::Override => PathBuf::from(custom.unwrap()),
                Store::Mise => PathBuf::from(mise.unwrap()),
                Store::Xdg => with_suffix(xdg.unwrap(), "/mise"),
                Store::Home => with_suffix(
                    env::var_os("HOME").ok_or("HOME: parameter not set")?,
                    "/.local/share/mise",
                ),
            },
        )
    }

    // Expand each existing symbolic link before traversing subsequent components,
    // including .. following a link. Absent suffixes still select a storage path.
    fn resolved(path: &Path, checkout: &Path) -> io::Result<PathBuf> {
        let mut current = checkout.to_owned();
        let mut remaining = VecDeque::from([(path.to_owned(), None)]);
        let mut expanding = HashSet::new();
        while let Some((path, finished_link)) = remaining.pop_front() {
            if let Some(link) = finished_link {
                expanding.remove(&link);
            }
            let mut parts = path.components();
            while let Some(part) = parts.next() {
                match part {
                    Component::RootDir => current = PathBuf::from("/"),
                    Component::CurDir => (),
                    Component::ParentDir => {
                        current.pop();
                    }
                    Component::Normal(name) => {
                        let next = current.join(name);
                        if let Ok(target) = fs::read_link(&next) {
                            if !expanding.insert(next.clone()) {
                                return Err(io::Error::other(format!(
                                    "too many symbolic links: {}",
                                    next.display()
                                )));
                            }
                            remaining.push_front((parts.as_path().to_owned(), Some(next)));
                            remaining.push_front((target, None));
                            break;
                        }
                        current = next;
                    }
                    Component::Prefix(_) => unreachable!(),
                }
            }
        }
        Ok(current)
    }

    fn checkout_storage(data: &Path, checkout: &Path) -> Result<Option<PathBuf>, String> {
        let installs = nonempty("MISE_INSTALLS_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| data.join("installs"));
        let store = nonempty("MISE_INSTALL_STORE_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| installs.clone());
        let downloads = nonempty("MISE_DOWNLOADS_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| data.join("downloads"));
        for path in [data, &installs, &store, &downloads] {
            let target = resolved(path, checkout).map_err(|e| e.to_string())?;
            if ci_storage(target.starts_with(checkout)) == "reject" {
                return Ok(Some(target));
            }
        }
        Ok(None)
    }

    // The caller's public hosted recipe refreshes organization release redirects only.
    fn fresh_recipe(source: &[u8], id: &[u8]) -> Vec<u8> {
        const PREFIX: &[u8] = b"url = \"https://github.com/chrono-harness/";
        const DOWNLOAD: &[u8] = b"/releases/download/";
        let mut out = Vec::with_capacity(source.len());
        for original in source.split_inclusive(|b| *b == b'\n') {
            let mut line = original;
            while let Some(start) = line.windows(PREFIX.len()).position(|bytes| bytes == PREFIX) {
                let after = start + PREFIX.len();
                let Some(length) = line[after..].iter().position(|b| *b == b'"') else {
                    break;
                };
                let end = after + length;
                let url = &line[after..end];
                let matched = url
                    .windows(DOWNLOAD.len())
                    .rposition(|bytes| bytes == DOWNLOAD)
                    .map(|offset| &url[offset + DOWNLOAD.len()..]);
                if matched.is_some_and(plain_asset) {
                    out.extend_from_slice(&line[..end]);
                    out.extend_from_slice(b"?request=");
                    out.extend_from_slice(id);
                    line = &line[end..];
                    break;
                } else {
                    out.extend_from_slice(&line[..after]);
                    line = &line[after..];
                }
            }
            out.extend_from_slice(line);
        }
        out
    }

    enum Failure {
        Child(u8),
        Error(String),
    }
    type ResultStep<T> = Result<T, Failure>;
    impl From<io::Error> for Failure {
        fn from(e: io::Error) -> Self {
            Self::Error(e.to_string())
        }
    }
    fn child(command: &mut Command, capture: bool) -> ResultStep<OsString> {
        command
            .stdin(Stdio::inherit())
            .stderr(Stdio::inherit())
            .stdout(if capture {
                Stdio::piped()
            } else {
                Stdio::inherit()
            });
        let result = command.output()?;
        if !result.status.success() {
            return Err(Failure::Child(shell_exit(
                result.status.code(),
                result.status.signal(),
            )));
        }
        let mut path = result.stdout;
        path.truncate(command_path_end(&path));
        Ok(OsString::from_vec(path))
    }

    fn batch(
        request: &Request,
        checkout: &Path,
        data: &Path,
        manager: &OsStr,
        stage: Option<&Path>,
        hosted: bool,
        rust: bool,
    ) -> ResultStep<()> {
        let mut tools = Vec::new();
        let mut fallback = Vec::new();
        let mut selected = std::collections::BTreeMap::new();
        for (name, variable) in &request.components {
            let fixed = nonempty(variable);
            if hosted && fixed.is_none() {
                return Err(Failure::Error(format!(
                    "{variable}: missing fixed {name} from the installation Action"
                )));
            }
            if let Some(path) = fixed {
                selected.insert(name, path);
            }
        }
        for name in &request.tools {
            tools.push((name.as_str(), selected.remove(name)));
        }
        for (name, fixed) in &tools {
            if let Some(path) = fixed {
                let mut prefix = nonempty("RUNNER_TEMP")
                    .ok_or_else(|| Failure::Error("RUNNER_TEMP: missing runner temp".into()))?;
                prefix.push("/chrono-component.");
                if !component_path(
                    path.as_bytes(),
                    prefix.as_bytes(),
                    format!("/{name}").as_bytes(),
                ) {
                    return Err(Failure::Error(format!("Invalid verified {name} path")));
                }
                if rustix::fs::access(Path::new(path), rustix::fs::Access::EXEC_OK).is_err() {
                    return Err(Failure::Child(1));
                }
            } else {
                fallback.push(format!("http:{name}"));
            }
        }
        let staged;
        let directory = if hosted {
            let path = match stage {
                Some(dir) => dir,
                None => {
                    let parent = env::var_os("RUNNER_TEMP")
                        .ok_or_else(|| Failure::Error("RUNNER_TEMP: parameter not set".into()))?;
                    staged = tempfile::Builder::new()
                        .prefix(&request.stage_prefix)
                        .rand_bytes(8)
                        .tempdir_in(parent)?;
                    staged.path()
                }
            };
            fs::write(
                path.join("mise.toml"),
                fresh_recipe(
                    &fs::read(checkout.join(&request.recipe))?,
                    path.file_name().unwrap().as_bytes(),
                ),
            )?;
            path
        } else {
            checkout
        };
        let manager_command = |cwd: &Path| {
            let mut cmd = Command::new(manager);
            cmd.current_dir(cwd).env("MISE_DATA_DIR", data);
            if hosted {
                let mut trusted = checkout.as_os_str().to_owned();
                trusted.push(":");
                trusted.push(directory);
                cmd.env("MISE_TRUSTED_CONFIG_PATHS", trusted);
            }
            cmd
        };
        if rust {
            child(manager_command(checkout).args(["install", "rust"]), false)?;
            let cargo = child(
                manager_command(checkout).args(["exec", "--", "rustup", "which", "cargo"]),
                true,
            )?;
            let cargo_bytes = cargo.as_bytes();
            let directory_end = cargo_bytes
                .iter()
                .rposition(|b| *b == b'/')
                .unwrap_or(cargo_bytes.len());
            let rustc = with_suffix(
                OsString::from_vec(cargo_bytes[..directory_end].to_vec()),
                "/rustc",
            )
            .into_os_string();
            tools.push(("cargo", Some(cargo)));
            tools.push(("rustc", Some(rustc)));
        }
        child(
            manager_command(directory).arg("install").args(fallback),
            false,
        )?;
        let bin = checkout.join(".chrono-harness/bin");
        fs::create_dir_all(&bin)?;
        for (name, fixed) in tools {
            let target = match fixed {
                Some(p) => p,
                None => child(manager_command(directory).args(["which", name]), true)?,
            };
            let link = bin.join(name);
            let old = fs::read_link(&link).ok();
            match binding(
                old.is_some(),
                old.as_ref().map(|p| p.as_os_str()) == Some(target.as_os_str()),
                link.exists(),
            ) {
                Link::Keep => (),
                Link::Reject => {
                    return Err(Failure::Error(format!(
                        "Cannot install {name}: .chrono-harness/bin/{name} already exists and is not a symlink"
                    )));
                }
                Link::Create => symlink(&target, &link)?,
                Link::Replace => {
                    let mut cmd = Command::new("ln");
                    child(cmd.arg("-sfn").arg(&target).arg(&link), false)?;
                }
            }
        }
        Ok(())
    }

    pub fn install(request_path: &Path, flags: &[OsString]) -> Result<u8, String> {
        let request: Request =
            serde_json::from_slice(&fs::read(request_path).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        if !variable_name(&request.storage_override)
            || request.stage_prefix.is_empty()
            || request.stage_prefix.contains('/')
            || request.tools.iter().any(|name| {
                name.is_empty()
                    || name.starts_with('-')
                    || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
            })
            || request
                .components
                .iter()
                .any(|(name, variable)| !request.tools.contains(name) || !variable_name(variable))
        {
            return Err("invalid batch installer declaration".into());
        }
        let checkout = env::current_dir().map_err(|e| e.to_string())?;
        let data = data_directory(&request.storage_override)?;
        if let Some(inside) = checkout_storage(&data, &checkout)? {
            eprintln!(
                "Choose a mise storage directory outside the checkout: {}",
                inside.display()
            );
            return Ok(2);
        }
        let rust = match flags {
            [] => false,
            [f] if f == "--with-rust" || f == "--with-rust=true" => true,
            [f] if f == "--with-rust=false" => false,
            _ => return Err("expected --with-rust or --with-rust=true|false".into()),
        };
        with_ci_manager(
            &request.stage_prefix,
            Some(data.as_os_str()),
            |manager, stage, hosted, _| match batch(
                &request,
                &checkout,
                &data,
                manager,
                stage,
                hosted,
                install_rust(hosted, rust),
            ) {
                Ok(()) => Ok(0),
                Err(Failure::Child(code)) => Ok(code),
                Err(Failure::Error(msg)) => Err(msg),
            },
        )
    }
}
