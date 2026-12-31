//! Adapt the existing mise selection and Rust distribution manifest to the archive downloader.
use super::equal_text;
use vstd::prelude::*;

#[path = "rustup_seed.rs"]
pub(crate) mod rustup_seed;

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

pub open spec fn official_archive_allowed(digest: Seq<u8>, url: Seq<u8>) -> bool {
    super::artifact_identity::digest_format(digest)
        && url.len() >= b"https://static.rust-lang.org/dist/"@.len()
        && forall|i: int| 0 <= i < b"https://static.rust-lang.org/dist/"@.len()
            ==> url[i] == b"https://static.rust-lang.org/dist/"@[i]
}

pub fn official_archive(digest: &[u8], url: &[u8]) -> (ok: bool)
    ensures ok == official_archive_allowed(digest@, url@),
{
    valid_declaration(digest, url, b"https://static.rust-lang.org/dist/")
}

pub(crate) const BAD_MANIFEST_VERSION: &str = "unsupported Rust distribution manifest version";
pub(crate) const NO_MINIMAL_PROFILE: &str = "missing official minimal profile";
pub(crate) const NO_NATIVE_TARGET: &str = "missing official native Rust target";
pub(crate) const EMPTY_PROFILE: &str = "empty official native Rust profile";

pub(crate) fn admit_manifest<P, T, M, N>(version: &str, minimal: M, native: N)
    -> (out: Result<(P, T), &'static str>)
    where M: FnOnce() -> Option<P>, N: FnOnce() -> Option<(bool, T)>,
    requires
        version@ == "2"@ ==> minimal.requires(()),
        forall|profile: P| version@ == "2"@ && #[trigger] minimal.ensures((), Some(profile))
            ==> native.requires(()),
    ensures if version@ != "2"@ {
        out == Err(BAD_MANIFEST_VERSION)
    } else {
        (minimal.ensures((), None) && out == Err(NO_MINIMAL_PROFILE))
            || exists|profile: P| #[trigger] minimal.ensures((), Some(profile))
                && match out {
                    Ok((selected, target)) => selected == profile && native.ensures((), Some((true, target))),
                    Err(reason) => reason == NO_NATIVE_TARGET && (native.ensures((), None)
                        || exists|row: T| #[trigger] native.ensures((), Some((false, row)))),
                }
    },
{
    if !equal_text(version, "2") {
        return Err(BAD_MANIFEST_VERSION);
    }
    let profile = minimal().ok_or(NO_MINIMAL_PROFILE)?;
    match native() {
        Some((true, row)) => Ok((profile, row)),
        Some((false, _)) | None => Err(NO_NATIVE_TARGET),
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
pub(crate) struct Component {
    pub(crate) pkg: String,
    pub(crate) target: String,
}

pub(crate) open spec fn first_row(
    name: Seq<char>, rows: Seq<Component>, target: Seq<char>, from: nat,
) -> Option<Component>
    decreases rows.len() - from,
{
    if from >= rows.len() {
        None
    } else if rows[from as int].pkg@ == name
        && (rows[from as int].target@ == target || rows[from as int].target@ == "*"@) {
        Some(rows[from as int])
    } else {
        first_row(name, rows, target, from + 1)
    }
}

fn first_component<'a>(name: &str, rows: &'a [Component], target: &str)
    -> (out: Option<&'a Component>)
    ensures match out {
        Some(row) => first_row(name@, rows@, target@, 0) == Some(*row),
        None => first_row(name@, rows@, target@, 0).is_none(),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(),
            first_row(name@, rows@, target@, 0) == first_row(name@, rows@, target@, i as nat),
        decreases rows.len() - i,
    {
        let row = &rows[i];
        if profile_component(name, row.target.as_str(), row.pkg.as_str(), target) {
            assert(first_row(name@, rows@, target@, i as nat) == Some(*row));
            return Some(row);
        }
        assert(first_row(name@, rows@, target@, i as nat)
            == first_row(name@, rows@, target@, (i + 1) as nat));
        i += 1;
    }
    None
}

pub(crate) open spec fn preferred_row(
    name: Seq<char>, components: Seq<Component>, extensions: Seq<Component>, target: Seq<char>,
) -> Option<Component> {
    match first_row(name, components, target, 0) {
        Some(row) => Some(row),
        None => first_row(name, extensions, target, 0),
    }
}

pub(crate) open spec fn profile_prefix(
    minimal: Seq<String>, components: Seq<Component>, extensions: Seq<Component>,
    target: Seq<char>, n: nat,
) -> Seq<Component>
    decreases n,
{
    if n == 0 || n > minimal.len() {
        Seq::empty()
    } else {
        let prior = profile_prefix(minimal, components, extensions, target, (n - 1) as nat);
        match preferred_row(minimal[n - 1]@, components, extensions, target) {
            Some(row) => prior.push(row),
            None => prior,
        }
    }
}

pub(crate) open spec fn component_values(rows: Seq<&Component>) -> Seq<Component> {
    Seq::new(rows.len(), |i: int| *rows[i])
}

pub(crate) fn select_components<'a>(
    minimal: &[String], components: &'a [Component], extensions: &'a [Component], target: &str,
) -> (out: Result<Vec<&'a Component>, &'static str>)
    ensures
        match out {
            Ok(rows) => rows.len() > 0
                && component_values(rows@) == profile_prefix(minimal@, components@, extensions@, target@, minimal.len() as nat),
            Err(reason) => reason == EMPTY_PROFILE
                && profile_prefix(minimal@, components@, extensions@, target@, minimal.len() as nat).len() == 0,
        },
{
    let mut selected = Vec::new();
    let mut i = 0;
    while i < minimal.len()
        invariant i <= minimal.len(),
            component_values(selected@) == profile_prefix(minimal@, components@, extensions@, target@, i as nat),
        decreases minimal.len() - i,
    {
        let name = minimal[i].as_str();
        let matched = match first_component(name, components, target) {
            Some(row) => Some(row),
            None => first_component(name, extensions, target),
        };
        assert(match matched {
            Some(row) => preferred_row(name@, components@, extensions@, target@) == Some(*row),
            None => preferred_row(name@, components@, extensions@, target@).is_none(),
        });
        if let Some(row) = matched {
            let ghost prior = selected@;
            selected.push(row);
            assert(component_values(selected@) =~= component_values(prior).push(*row));
        }
        assert(component_values(selected@)
            == profile_prefix(minimal@, components@, extensions@, target@, (i + 1) as nat));
        i += 1;
    }
    if selected.len() == 0 { Err(EMPTY_PROFILE) } else { Ok(selected) }
}

pub(crate) struct ArchiveMetadata<'a> {
    pub(crate) available: bool,
    pub(crate) digest: Option<&'a str>,
    pub(crate) url: Option<&'a str>,
}

pub(crate) enum ArchiveError { Package, Checksum, Url, Declaration }

pub(crate) fn admit_archive<'a>(metadata: Option<ArchiveMetadata<'a>>)
    -> (out: Result<(&'a str, &'a str), ArchiveError>)
    ensures out == match metadata {
        Some(ArchiveMetadata { available: true, digest: Some(digest), url: Some(url) }) =>
            if official_archive_allowed(vstd::utf8::encode_utf8(digest@), vstd::utf8::encode_utf8(url@)) {
                Ok((digest, url))
            } else { Err(ArchiveError::Declaration) },
        Some(ArchiveMetadata { available: true, digest: Some(_), .. }) => Err(ArchiveError::Url),
        Some(ArchiveMetadata { available: true, .. }) => Err(ArchiveError::Checksum),
        _ => Err(ArchiveError::Package),
    },
{
    let Some(ArchiveMetadata { available: true, digest, url }) = metadata else {
        return Err(ArchiveError::Package);
    };
    let digest = digest.ok_or(ArchiveError::Checksum)?;
    let url = url.ok_or(ArchiveError::Url)?;
    if !official_archive(digest.as_bytes(), url.as_bytes()) {
        return Err(ArchiveError::Declaration);
    }
    Ok((digest, url))
}

pub(crate) fn stage_admitted<'a, E, A, D, S>(
    admission: Result<(&'a str, &'a str), E>, download: D, seed: S,
) -> (out: Result<A, E>)
    where D: FnOnce(&'a str, &'a str) -> Result<A, E>, S: FnOnce(A) -> Result<A, E>,
    requires match admission {
        Err(_) => true,
        Ok((digest, url)) => download.requires((digest, url))
            && forall|archive: A| #[trigger] download.ensures((digest, url), Ok::<A, E>(archive))
                ==> seed.requires((archive,)),
    },
    ensures match admission {
        Err(error) => out == Err(error),
        Ok((digest, url)) => (out.is_err() && download.ensures((digest, url), out))
            || exists|archive: A| #[trigger] download.ensures((digest, url), Ok::<A, E>(archive))
                && seed.ensures((archive,), out),
    },
{
    let (digest, url) = admission?;
    seed(download(digest, url)?)
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::rustup_seed::seed_archive;
    use super::{
        ArchiveError, ArchiveMetadata, Component, admit_archive, admit_manifest, native_target,
        pinned_minimal, select_components, stage_admitted,
    };
    use crate::{
        bindings::{self, Environment},
        construction::{BuildFailure, NativeSteps, execute_ordered},
        download::prepare_pinned,
        files::{checked_path, resolve_program, sha256},
        profile,
        verified_bindings::{archive_matches, process_exit},
    };
    use serde::Deserialize;
    use std::collections::BTreeMap;
    use std::{
        env, fs,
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

    // verus-boundary e2803501567a29709c3159dc477af56ee4cd481b401d4794e85fbee44847416c Supply native observations to manifest and archive admission, component selection, and ordered download and seeding.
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
        let (profile, native) = admit_manifest(
            &manifest.version,
            || manifest.profiles.get("minimal"),
            || {
                manifest
                    .pkg
                    .get("rust")
                    .and_then(|pkg| pkg.target.get(target))
                    .map(|row| (row.available, row))
            },
        )?;
        let components =
            select_components(profile, &native.components, &native.extensions, target)?;
        let downloads = checked_path(&home, "downloads")?;
        fs::create_dir_all(&downloads).map_err(|error| error.to_string())?;
        execute_ordered(
            components.len(),
            &mut NativeSteps(|i: usize| {
                let component = components[i];
                let name = &component.pkg;
                let package = manifest
                    .pkg
                    .get(name)
                    .and_then(|pkg| pkg.target.get(&component.target))
                    .map(|row| ArchiveMetadata {
                        available: row.available,
                        digest: row.xz_hash.as_deref(),
                        url: row.xz_url.as_deref(),
                    });
                let admission = admit_archive(package).map_err(|error| match error {
                    ArchiveError::Package => {
                        BuildFailure::from(format!("missing official Rust package {name}"))
                    }
                    ArchiveError::Checksum => "missing Rust archive checksum".into(),
                    ArchiveError::Url => "missing Rust archive URL".into(),
                    ArchiveError::Declaration => {
                        format!("invalid official Rust archive for {name}").into()
                    }
                });
                let archive = stage_admitted(
                    admission,
                    |digest, url| {
                        prepare_pinned(
                            &root,
                            digest,
                            &format!("{cache}/{digest}"),
                            &curl,
                            &format!(".chrono-harness/state/rustup-archives/{name}.headers"),
                            url,
                            &environment,
                        )
                    },
                    |archive| {
                        seed_archive(
                            &root.join(&archive.path),
                            &downloads,
                            &archive.sha256,
                            |source, stage| fs::hard_link(source, stage),
                        )
                        .map_err(|error| error.to_string())?;
                        Ok(archive)
                    },
                )?;
                eprintln!(
                    "Rust archive {name} for {target}: {} {}",
                    archive.status, archive.sha256
                );
                Ok(())
            }),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::prepare;
