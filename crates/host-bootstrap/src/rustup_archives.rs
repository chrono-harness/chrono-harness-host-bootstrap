//! Adapt the existing mise selection and Rust distribution manifest to the archive downloader.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::download::valid_declaration;
#[cfg(not(verus_keep_ghost))]
use crate::download::valid_declaration;

verus! {
pub fn native_target(asset: &str) -> (target: Option<&'static str>)
    ensures target == if asset@ == "linux-x64"@ { Some("x86_64-unknown-linux-gnu") }
        else if asset@ == "macos-arm64"@ { Some("aarch64-apple-darwin") }
        else { None },
{
    if str::eq(asset, "linux-x64") { Some("x86_64-unknown-linux-gnu") }
    else if str::eq(asset, "macos-arm64") { Some("aarch64-apple-darwin") }
    else { None }
}

fn decimal_part(value: &[u8]) -> (ok: bool)
    ensures ok == (value.len() > 0 && forall|i: int| 0 <= i < value.len()
        ==> b'0' <= (#[trigger] value@[i]) <= b'9'),
{
    if value.len() == 0 { return false; }
    let mut i = 0;
    while i < value.len()
        invariant i <= value.len(), value.len() > 0,
            forall|j: int| 0 <= j < i ==> b'0' <= (#[trigger] value@[j]) <= b'9',
        decreases value.len() - i,
    {
        let b = value[i];
        if b < b'0' || b > b'9' { return false; }
        i += 1;
    }
    true
}

pub fn pinned_minimal(parts: &[&str], requested: &str, resolved: &str, profile: &str)
    -> (ok: bool)
    ensures ok == (parts.len() == 3 && requested@ == resolved@ && profile@ == "minimal"@
        && (forall|i: int| 0 <= i < 3 ==> vstd::utf8::encode_utf8((#[trigger] parts@[i])@).len() > 0)
        && (forall|i: int, j: int| 0 <= i < 3 && 0 <= j < vstd::utf8::encode_utf8(parts@[i]@).len()
            ==> b'0' <= (#[trigger] vstd::utf8::encode_utf8(parts@[i]@)[j]) <= b'9')),
{
    parts.len() == 3
        && str::eq(requested, resolved)
        && str::eq(profile, "minimal")
        && decimal_part(parts[0].as_bytes())
        && decimal_part(parts[1].as_bytes())
        && decimal_part(parts[2].as_bytes())
}

pub fn profile_component(name: &str, target: &str, package: &str, platform: &str) -> (ok: bool)
    ensures ok == (name@ == package@ && (target@ == platform@ || target@ == "*"@)),
{
    str::eq(name, package) && (str::eq(target, platform) || str::eq(target, "*"))
}

pub fn official_archive(digest: &[u8], url: &[u8]) -> (ok: bool)
    ensures ok == (super::artifact_identity::digest_format(digest@)
        && url@.len() >= b"https://static.rust-lang.org/dist/"@.len()
        && forall|i: int| 0 <= i < b"https://static.rust-lang.org/dist/"@.len()
            ==> url@[i] == b"https://static.rust-lang.org/dist/"@[i]),
{
    valid_declaration(digest, url, b"https://static.rust-lang.org/dist/")
}

pub(crate) fn publish_seed<E, C, P>(
    linked: Result<(), (Option<i32>, E)>,
    cross_device: i32,
    copy: C,
    publish: P,
) -> (out: Result<(), E>)
    where C: FnOnce() -> Result<(), E>, P: FnOnce() -> Result<(), E>,
    requires match linked {
        Ok(()) => publish.requires(()),
        Err((errno, _)) => errno == Some(cross_device) ==> (
            copy.requires(()) && (copy.ensures((), Ok::<(), E>(())) ==> publish.requires(()))
        ),
    },
    ensures match linked {
        Ok(()) => publish.ensures((), out),
        Err((errno, error)) => if errno != Some(cross_device) {
            out == Err(error)
        } else {
            (out.is_err() && copy.ensures((), out))
                || (copy.ensures((), Ok::<(), E>(())) && publish.ensures((), out))
        },
    },
{
    if let Err((errno, error)) = linked {
        if errno != Some(cross_device) {
            return Err(error);
        }
        copy()?;
    }
    publish()
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{native_target, official_archive, pinned_minimal, profile_component, publish_seed};
    use crate::{
        bindings::{self, Environment},
        construction::BuildFailure,
        download::prepare_pinned,
        files::{checked_path, resolve_program, sha256},
        profile,
        verified_bindings::{archive_matches, equal_text, process_exit},
    };
    use serde::Deserialize;
    use std::collections::BTreeMap;
    use std::{
        env, fs, io,
        os::unix::process::ExitStatusExt,
        path::{Path, PathBuf},
        process::Command,
    };

    const DIST: &str = "https://static.rust-lang.org";

    #[derive(Deserialize)]
    struct Selection {
        requested_version: String,
        version: String,
        source: SelectionSource,
    }

    #[derive(Deserialize)]
    struct SelectionSource {
        path: PathBuf,
    }

    #[derive(Deserialize)]
    struct Manifest {
        #[serde(rename = "manifest-version")]
        version: String,
        profiles: BTreeMap<String, Vec<String>>,
        pkg: BTreeMap<String, Package>,
    }

    #[derive(Deserialize)]
    struct Package {
        target: BTreeMap<String, Target>,
    }

    #[derive(Deserialize)]
    struct Target {
        available: bool,
        #[serde(default)]
        components: Vec<Component>,
        #[serde(default)]
        extensions: Vec<Component>,
        xz_hash: Option<String>,
        xz_url: Option<String>,
    }

    #[derive(Deserialize)]
    struct Component {
        pkg: String,
        target: String,
    }

    // verus-boundary 97a486313f26c74d5c57d64d321e4c3426f4e1c1621ebbcac8e8d6b1f2465763 Read native process output and preserve the observed child status.
    fn checked_output(cmd: &mut Command) -> Result<String, BuildFailure> {
        let output = cmd.output().map_err(|error| error.to_string())?;
        if !output.status.success() {
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            return Err(BuildFailure {
                message: format!("Rust archive preparation: {diagnostic}"),
                exit_code: process_exit(output.status.code(), output.status.signal()),
            });
        }
        String::from_utf8(output.stdout).map_err(|error| error.to_string().into())
    }

    // verus-boundary 99d4ddd5cd0a28db9bfd023ecf37c1ef98e3ddfedb101d60ea4dcdfac6af1668 Decode the mise observation and split the version for pinned_minimal.
    fn selected_release(mise: &Path) -> Result<String, BuildFailure> {
        let json = checked_output(Command::new(mise).args(["ls", "--current", "--json", "rust"]))?;
        let [row]: [Selection; 1] =
            serde_json::from_str(&json).map_err(|error| error.to_string())?;
        let profile = checked_output(
            Command::new(mise)
                .args(["config", "get", "--file"])
                .arg(&row.source.path)
                .arg("tools.rust.profile"),
        )?;
        let segments: Vec<_> = row.requested_version.split('.').collect();
        if !pinned_minimal(
            &segments,
            &row.requested_version,
            &row.version,
            profile.trim(),
        ) {
            return Err("Rust archive caching needs one numbered mise Rust release with the minimal profile".into());
        }
        Ok(row.version)
    }

    // verus-boundary 64542e082529f865fb833bbdb611b7640dee5dd65975da3a5a5824f2119fcee3 Supply the native curl observation for one official metadata file.
    fn fetch_metadata(
        root: &Path,
        curl: &Path,
        environment: &Environment,
        url: &str,
        destination: &Path,
    ) -> Result<(), BuildFailure> {
        let path = destination.to_str().ok_or("non-UTF-8 Rust manifest path")?;
        checked_output(&mut bindings::command(
            root,
            curl,
            &[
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
                path,
                url,
            ],
            environment,
        )?)?;
        Ok(())
    }

    // verus-boundary b052845d0e731f20c6dc15589928cb6e481346af8e595c805786f4073baff49b Stage on the destination filesystem and supply the link observation, copy and rename to publish_seed.
    pub fn seed_archive(
        source: &Path,
        downloads: &Path,
        digest: &str,
        link: impl FnOnce(&Path, &Path) -> io::Result<()>,
    ) -> Result<(), BuildFailure> {
        let temporary = tempfile::tempdir_in(downloads).map_err(|error| error.to_string())?;
        let stage = temporary.path().join("archive");
        let linked = link(source, &stage).map_err(|error| (error.raw_os_error(), error));
        publish_seed(
            linked,
            libc::EXDEV,
            || fs::copy(source, &stage).map(|_| ()),
            || fs::rename(&stage, downloads.join(digest)),
        )
        .map_err(|error| error.to_string().into())
    }

    // verus-boundary 26647aee3c4c3ed06306c44361b18bc8d25ee3c3c1ddbec9af92cc174037b46f Decode native observations for target selection, manifest admission, profile matching and digest-checked archive staging.
    pub(crate) fn prepare(mise: &Path, asset: &str, cache: &Path) -> Result<(), BuildFailure> {
        let root = env::current_dir().map_err(|error| error.to_string())?;
        let environment: Environment = env::vars_os().collect();
        let cache = cache
            .to_str()
            .ok_or("non-UTF-8 Rust archive cache directory")?
            .trim_end_matches('/');
        profile::path(&root, cache, b".chrono-harness/cache/")?;
        let rustup_home = env::var("RUSTUP_HOME")
            .map_err(|_| "Rust archive caching needs an explicit RUSTUP_HOME")?;
        let relative = Path::new(&rustup_home)
            .strip_prefix(&root)
            .map_err(|_| "Rust archive caching needs a checkout-owned RUSTUP_HOME")?;
        let home = checked_path(&root, relative.to_str().ok_or("non-UTF-8 RUSTUP_HOME")?)?;
        let target = native_target(asset).ok_or("unsupported native Rust archive target")?;
        let version = selected_release(mise)?;
        let curl = resolve_program(&root, "curl", env::var("PATH").ok().as_deref())?;
        let metadata = tempfile::tempdir().map_err(|error| error.to_string())?;
        let manifest = metadata.path().join("channel.toml");
        let sidecar = metadata.path().join("channel.toml.sha256");
        let manifest_url = format!("{DIST}/dist/channel-rust-{version}.toml");
        fetch_metadata(
            &root,
            &curl,
            &environment,
            &format!("{manifest_url}.sha256"),
            &sidecar,
        )?;
        fetch_metadata(&root, &curl, &environment, &manifest_url, &manifest)?;
        let checksum = fs::read_to_string(&sidecar).map_err(|error| error.to_string())?;
        let expected = checksum
            .split_ascii_whitespace()
            .next()
            .ok_or("missing official Rust manifest SHA-256")?;
        let manifest = fs::read_to_string(manifest).map_err(|error| error.to_string())?;
        if !archive_matches(sha256(manifest.as_bytes()).as_bytes(), expected.as_bytes()) {
            return Err("official Rust manifest checksum mismatch".into());
        }
        let manifest: Manifest = toml::from_str(&manifest).map_err(|error| error.to_string())?;
        if !equal_text(&manifest.version, "2") {
            return Err("unsupported Rust distribution manifest version".into());
        }
        let profile = manifest
            .profiles
            .get("minimal")
            .ok_or("missing official minimal profile")?;
        let native = manifest
            .pkg
            .get("rust")
            .and_then(|pkg| pkg.target.get(target))
            .filter(|row| row.available)
            .ok_or("missing official native Rust target")?;
        let components: Vec<_> = profile
            .iter()
            .filter_map(|name| {
                native
                    .components
                    .iter()
                    .chain(&native.extensions)
                    .find(|row| profile_component(name, &row.target, &row.pkg, target))
            })
            .collect();
        if components.is_empty() {
            return Err("empty official native Rust profile".into());
        }
        let downloads = checked_path(&home, "downloads")?;
        fs::create_dir_all(&downloads).map_err(|error| error.to_string())?;
        for component in components {
            let name = &component.pkg;
            let package = manifest
                .pkg
                .get(name)
                .and_then(|pkg| pkg.target.get(&component.target))
                .filter(|row| row.available)
                .ok_or_else(|| format!("missing official Rust package {name}"))?;
            let digest = package
                .xz_hash
                .as_deref()
                .ok_or("missing Rust archive checksum")?;
            let url = package
                .xz_url
                .as_deref()
                .ok_or("missing Rust archive URL")?;
            if !official_archive(digest.as_bytes(), url.as_bytes()) {
                return Err(format!("invalid official Rust archive for {name}").into());
            }
            let archive = prepare_pinned(
                &root,
                digest,
                &format!("{cache}/{digest}"),
                &curl,
                &format!(".chrono-harness/state/rustup-archives/{name}.headers"),
                url,
                &environment,
            )?;
            seed_archive(
                &root.join(&archive.path),
                &downloads,
                &archive.sha256,
                |source, stage| fs::hard_link(source, stage),
            )?;
            eprintln!(
                "Rust archive {name} for {target}: {} {}",
                archive.status, archive.sha256
            );
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::prepare;
#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
pub use native::seed_archive;
