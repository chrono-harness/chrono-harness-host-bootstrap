//! 正式构建消费官方 Cargo-Verus 的原输出、编译器 checksum 和原库字节。
#[cfg(not(verus_keep_ghost))]
use crate::compiler::{self, OutputContract};
#[cfg(not(verus_keep_ghost))]
use crate::files::file_identity;
#[cfg(not(verus_keep_ghost))]
use crate::retention;
#[cfg(not(verus_keep_ghost))]
use crate::verified_cargo::{
    self as cargo, Artifact, BuildTargets, Cargo, Identity, Record, TargetIdentity,
};
#[cfg(not(verus_keep_ghost))]
use crate::{bindings::Environment, construction::BuildFailure, execution, profile};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::json;
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Library {
    pub manifest: String,
    pub source: String,
    pub target: String,
    pub sources: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Binary {
    pub source: String,
    pub target: String,
    pub published: String,
    pub dependency_prefix: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub schema: String,
    pub owner: String,
    pub operation: String,
    pub projects: String,
    pub recovery_operation: String,
    pub manifest: String,
    pub target: String,
    pub cargo_verus: String,
    pub verus_directory: String,
    pub rust_toolchain: String,
    pub output_contract: OutputContract,
    pub library: Library,
    pub binary: Binary,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Proof {
    schema: String,
    inputs: String,
    operation: execution::Operation,
    stdout: String,
    stderr: Vec<u8>,
    artifact: Artifact,
    libraries: Vec<Identity>,
    dependency: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
struct Admission {
    schema: &'static str,
    proof_cache: Identity,
    library: Vec<Identity>,
    binary: Identity,
    proof_reused: bool,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bbd655818dbd8ebb64ee23473ffbd18511905888ca4a2ecd5f702b00c2a68946 Observe symlink metadata and supply a limited file reader to read_original.
pub(crate) fn bounded(path: &Path) -> Result<Vec<u8>, String> {
    let metadata = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    read_original(
        metadata.is_file(),
        metadata.len(),
        |limit| {
            let mut bytes = Vec::new();
            fs::File::open(path)
                .map_err(|e| e.to_string())?
                .take(limit)
                .read_to_end(&mut bytes)
                .map_err(|e| e.to_string())?;
            Ok(bytes)
        },
        format!(
            "E_VERUS_BUILD: original exceeds its registered bound: {}",
            path.display()
        ),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8e4f9a65fb09a3b8f2926f638ea6600cb29420593eb042c38fc17f9abfaba293 Read the file digest and length, converting the native path to UTF-8 for the receipt.
fn identity(path: &Path) -> Result<Identity, String> {
    let (sha256, length) = file_identity(path)?;
    Ok(Identity {
        path: path.to_str().ok_or("non UTF-8 compiler artifact")?.into(),
        sha256,
        length,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6b4880029d55c6be96370986e3a1a89093709d32fd7ef7d63a50743b28d2a44f Pass symlink_metadata and bounded filesystem copy to preserve_original.
fn preserve_if_present(source: &Path, destination: &Path) -> Result<(), String> {
    let probe = fs::symlink_metadata(source).map(|_| ()).map_err(|error| {
        (
            error.kind() == std::io::ErrorKind::NotFound,
            error.to_string(),
        )
    });
    preserve_original(probe, || {
        fs::write(destination, bounded(source)?).map_err(|e| e.to_string())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4301e5cec366f8853479fc95d9e1414af6230be5bca0a237d71bed11e3199d60 Serialize JSON to a temporary file and persist it in the requested parent directory.
pub(crate) fn persist(path: &Path, value: &impl Serialize) -> Result<(), String> {
    let parent = path.parent().ok_or("missing proof parent")?;
    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    let mut temporary = tempfile::NamedTempFile::new_in(parent).map_err(|e| e.to_string())?;
    serde_json::to_writer(temporary.as_file_mut(), value).map_err(|e| e.to_string())?;
    temporary.persist(path).map_err(|e| e.to_string())?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary eca0a10925964124c125a64da8101ec4be9df505e14668f734ac0edf337084be Stream raw JSON and pair checked compiler replies with their Cargo deserializer in decoded_record.
fn records(raw: &[u8], contract: &OutputContract) -> Result<Vec<Record>, String> {
    let rows: Vec<&serde_json::value::RawValue> = serde_json::Deserializer::from_slice(raw)
        .into_iter()
        .collect::<Result<_, _>>()
        .map_err(|e| format!("E_VERUS_BUILD: complete Cargo stdout rejected: {e}"))?;
    let texts: Vec<_> = rows.iter().map(|row| row.get()).collect();
    let accepted = compiler::proof_rows(contract, &texts)?;
    rows.into_iter()
        .zip(accepted)
        .map(|(row, result)| {
            decoded_record(result, || {
                serde_json::from_str::<Cargo>(row.get())
                    .map_err(|e| format!("E_VERUS_BUILD: complete Cargo stdout rejected: {e}"))
            })
        })
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 49266ec25686581bef00094ba07193867fa11c6f96d4c5aee9e3eb0f4e9bba7d Convert native manifest and source paths to text for artifact_selected.
fn selected(artifact: &Artifact, manifest: &Path, source: &Path, name: &str, kind: &str) -> bool {
    cargo::artifact_selected(
        artifact,
        &manifest.to_string_lossy(),
        &source.to_string_lossy(),
        name,
        kind,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fcb80ff211b9def9f039b7d6326450d36ce2ea183c3b5377ba795a04a05587d4 Supply registered paths and reported filenames to compiler_library_paths and required_library before OS path conversion.
fn library_paths(
    root: &Path,
    config: &Config,
    artifact: &Artifact,
) -> Result<(PathBuf, Vec<PathBuf>), String> {
    let directory = profile::path(root, &config.target, b"")?.join("debug/deps");
    let paths = required_library(cargo::compiler_library_paths(
        directory.as_os_str().as_encoded_bytes(),
        config.library.target.as_bytes(),
        &artifact.filenames,
        artifact.executable.is_some(),
    ))?;
    let path = |bytes: &[u8]| -> Result<PathBuf, String> {
        Ok(PathBuf::from(
            std::str::from_utf8(bytes).map_err(|e| e.to_string())?,
        ))
    };
    Ok((
        path(&paths.dependency)?,
        paths
            .outputs
            .iter()
            .map(|bytes| path(bytes))
            .collect::<Result<Vec<_>, _>>()?,
    ))
}

#[cfg(not(verus_keep_ghost))]
impl SourcePaths {
    // verus-boundary d08523636979ecd04db8a64ecc1818cee92b9137be0c721bcb0d658058ccd813 Provide literal PathBuf and filesystem canonicalization callbacks to source_path.
    fn identity(&self, path: &Path) -> Result<PathBuf, String> {
        source_path(
            matches!(self, Self::Literal),
            || path.to_owned(),
            || fs::canonicalize(path).map_err(|e| e.to_string()),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary db6f8831e51f4a8e31700e00e0dcca52f82822d52626967b3425887b463b0361 Decode compiler JSON, supply native path joins and comparisons to source_path and mark_source, and query checksums through checked_dependency.
pub(crate) fn bind_dependency(
    manifest: &Path,
    dependency: &Path,
    outputs: &[PathBuf],
    required: &[PathBuf],
    names: SourcePaths,
) -> Result<Vec<u8>, String> {
    let raw = bounded(dependency)?;
    let stem = dependency.with_extension("");
    let paths = compiler::compiler::<Option<Vec<Vec<u8>>>>(json!({"operation":"dependency-paths","dependency":raw,"stem":stem.as_os_str().as_encoded_bytes()}))?
        .ok_or("E_VERUS_BUILD: compiler dependency header rejected")?;
    let mut bindings = Vec::new();
    let required = required
        .iter()
        .map(|path| names.identity(path))
        .collect::<Result<Vec<_>, _>>()?;
    let mut seen = vec![false; required.len()];
    for path in paths {
        let text = std::str::from_utf8(&path).map_err(|e| e.to_string())?;
        let absolute = source_path(
            Path::new(text).is_absolute(),
            || PathBuf::from(text),
            || {
                Ok::<_, String>(
                    manifest
                        .parent()
                        .ok_or("missing compiler working directory")?
                        .join(text),
                )
            },
        )?;
        let observed = identity(&absolute)?;
        let actual = names.identity(&absolute)?;
        mark_source(&mut seen, |i| actual == required[i]);
        bindings.push(
            json!({"path":path,"sha256":observed.sha256.into_bytes(),"length":observed.length}),
        );
    }
    let mut targets = vec![dependency.as_os_str().as_encoded_bytes().to_vec()];
    targets.extend(
        outputs
            .iter()
            .map(|p| p.as_os_str().as_encoded_bytes().to_vec()),
    );
    checked_dependency(raw, &seen, |raw| {
        compiler::compiler::<bool>(
            json!({"operation":"dependency-matches","dependency":raw,"targets":targets,"sources":bindings}),
        )
    })
}

/// Admit the original compiler dependency information supplied by an independent owner check.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0a4ca3d4f4d5f851c45b5424f6d50e9768d8e0fccde9e4e963fbeac9822204c8 Supply the bounded dep-info, header and source digest probes to owner_sources, check_alias and required_compiler_paths.
pub fn check_owner_sources(
    kind: &str,
    output: &Path,
    sources: &[String],
    query: impl Fn(serde_json::Value) -> Result<serde_json::Value, String>,
) -> Result<(), String> {
    let mut dependency = output.as_os_str().to_os_string();
    dependency.push(".d");
    let dependency = PathBuf::from(dependency);
    owner_sources(
        kind,
        sources.len(),
        || bounded(&dependency),
        |raw| {
            use std::os::unix::ffi::OsStringExt;
            let result = query(json!({"operation":"dependency-header", "dependency":raw}))?;
            let header: Option<(Vec<u8>, Vec<Vec<u8>>)> =
                serde_json::from_value(result).map_err(|e| e.to_string())?;
            let (stem, paths) = header.ok_or("invalid native compiler dependency header")?;
            let mut declared = std::ffi::OsString::from_vec(stem);
            declared.push(".d");
            let declared = Path::new(&declared);
            let lexical = declared.cmp(dependency.as_path());
            check_alias(lexical, || {
                let original = fs::symlink_metadata(declared).map_err(|e| e.to_string())?;
                let selected = fs::canonicalize(&dependency).map_err(|e| e.to_string())?;
                let actual = fs::canonicalize(declared).map_err(|e| e.to_string())?;
                Ok((original.file_type().is_file(), actual.cmp(&selected)))
            })?;
            Ok(required_compiler_paths(&paths, sources))
        },
        |raw| {
            let bindings = sources
                .iter()
                .map(|name| {
                    let (digest, length) = file_identity(Path::new(name))?;
                    Ok(json!({"path":name.as_bytes(),"sha256":digest.as_bytes(),"length":length}))
                })
                .collect::<Result<Vec<_>, String>>()?;
            serde_json::from_value(query(json!({"operation":"dependency-matches","dependency":raw,
                "targets":[dependency.as_os_str().as_encoded_bytes(),output.as_os_str().as_encoded_bytes()],
                "sources":bindings}))?).map_err(|e| e.to_string())
        },
        format!("unknown compiler output kind {kind:?}"),
        format!("{kind} compiler sources differ for {}", output.display()),
    )
}

/// Collect the original result of a required owner operation after execution.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6e73552315ab162dfe5ecf77a28926e15a482171f000ba027f92ddb6b9c18f0b Read report bytes and library metadata and supply the compiler JSON and source probes to proof_original.
pub fn check_owner_proof(
    contract: &OutputContract,
    report: &Path,
    output: &Path,
    sources: &[String],
    query: impl Fn(serde_json::Value) -> Result<serde_json::Value, String>,
) -> Result<String, String> {
    let original = String::from_utf8(bounded(report)?).map_err(|e| e.to_string())?;
    let artifact = fs::symlink_metadata(output).map_err(|e| e.to_string())?;
    proof_original(
        original,
        artifact.file_type().is_file(),
        artifact.len(),
        |text| {
            let verdict =
                query(json!({"operation":"proof-rows","contract":contract,"rows":[text]}))?;
            serde_json::from_value(verdict).map_err(|e| e.to_string())
        },
        || check_owner_sources("proof", output, sources, &query),
        format!("missing compiler library: {}", output.display()),
        format!("unexpected verifier report: {}", report.display()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3dc7522cd30238b2e1c305d2401beabb546f2f17b531aef1020dccb54b321926 Hash observed bytes and provide the host state path resolver to original_stream.
fn stream_matches(root: &Path, stream: &execution::Stream, bytes: &[u8]) -> Result<(), String> {
    original_stream(
        &crate::files::sha256(bytes),
        bytes.len() as u64,
        &stream.sha256,
        stream.size,
        || profile::path(root, &stream.path, b".chrono-harness/state/").map(|_| ()),
    )
}

/// 官方构建进程仍由既有 runner 执行；这里不实现编译器 wrapper。
#[cfg(not(verus_keep_ghost))]
// verus-boundary e5a683d6943a27b0a180b9ced027469f4991b80cce9fab6b209e57aa7f6d8fae Pass the caller streams and environment to the initial recoverable native build attempt.
pub fn build(
    root: &Path,
    declaration: &str,
    inherited: &Environment,
    stdout: &mut (impl Write + Send),
    stderr: &mut (impl Write + Send),
) -> Result<(), BuildFailure> {
    build_attempt(root, declaration, inherited, stdout, stderr, true)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 955081be3afb4dac8f83c9c828051c5b17348cd6d90160985d0846e39f34906a Own the temporary directory and perform retention publication and cleanup IO under verified keep, status and close selection.
fn build_attempt(
    root: &Path,
    declaration: &str,
    inherited: &Environment,
    stdout: &mut (impl Write + Send),
    stderr: &mut (impl Write + Send),
    can_recover: bool,
) -> Result<(), BuildFailure> {
    let parent = profile::path(
        root,
        ".chrono-harness/state/proved-builds",
        b".chrono-harness/state/",
    )?;
    fs::create_dir_all(&parent).map_err(|e| e.to_string())?;
    let temporary = tempfile::Builder::new()
        .prefix("build-")
        .tempdir_in(parent)
        .map_err(|e| e.to_string())?;
    let result = run_attempt(
        root,
        declaration,
        inherited,
        stdout,
        stderr,
        can_recover,
        temporary.path(),
    );
    let rejected = temporary
        .path()
        .join("cache-rejected.json")
        .try_exists()
        .unwrap_or(true);
    finish_directory(
        temporary,
        result,
        rejected,
        |temporary, result, status| {
            let directory = temporary.keep();
            let retained = (|| -> Result<(), String> {
                let relative = directory
                    .strip_prefix(root)
                    .map_err(|e| e.to_string())?
                    .to_str()
                    .ok_or("non UTF-8 original directory")?;
                let consumer = format!("proved-build-repair:{relative}");
                let outcome = serde_json::json!({"owner":"registered build caller", "consumer":consumer,
                "status":status,
                "retention":"release after diagnosis/acceptance; rebuildable originals reclaimed within seven days after consumers end"});
                let declaration = if let Some(publication) =
                    retention::enroll(root, "check-original", &directory, outcome.clone())?
                {
                    let original = publication.protect_consumer(&consumer)?;
                    let declaration = serde_json::json!({"schema":"chrono-retention-consumer/v1","consumer":consumer,
                    "purpose":"registered build caller diagnosis and acceptance; release when consumed","originals":[original]});
                    publication.complete(outcome)?;
                    Some(declaration)
                } else {
                    None
                };
                writeln!(stderr, "{}", serde_json::json!({"reason":"chrono-proved-build-original", "path":relative,"consumer":consumer,"report_consumer":declaration})).map_err(|e| e.to_string())?;
                Ok(())
            })();
            retained_result(
                result.map_err(|failure| (failure.message, failure.exit_code)),
                retained,
                &directory.display().to_string(),
            )
            .map_err(|(message, exit_code)| BuildFailure { message, exit_code })
        },
        |temporary| {
            temporary
                .close()
                .map_err(|e| BuildFailure::from(e.to_string()))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 37e578875b01dfd1320fa6cbb22c186a3b1034a110ecf856e2d0e9f287ffa3ab Run the native compiler and recovery commands and supply file observations and retention effects under verified exit, retry, rejection preservation and cache policy.
fn run_attempt(
    root: &Path,
    declaration: &str,
    inherited: &Environment,
    stdout: &mut (impl Write + Send),
    stderr: &mut (impl Write + Send),
    can_recover: bool,
    directory: &Path,
) -> Result<(), BuildFailure> {
    let raw = profile::read(root, declaration, b".chrono-harness/ci/")?;
    let config: Config =
        serde_json::from_value(crate::codec::json(&raw)?).map_err(|e| e.to_string())?;
    if !cargo::registered_sources(
        &config.schema,
        &config.library.source,
        &config.library.sources,
    ) {
        return Err("E_VERUS_BUILD: invalid build registration".into());
    }
    compiler::compiler::<()>(
        json!({"operation":"validate-contract","contract":config.output_contract}),
    )?;
    let manifest = profile::path(root, &config.manifest, b"")?;
    let target = profile::path(root, &config.target, b"")?;
    let verus = profile::path(root, &config.verus_directory, b".chrono-harness/bin/")?;
    let executable = profile::path(root, &config.cargo_verus, b".chrono-harness/bin/")?;
    let projects = profile::read(root, &config.projects, b".chrono-harness/")?;
    let mut methods = execution::methods(&projects)?;
    let mut recovery = methods
        .remove(&config.recovery_operation)
        .ok_or("E_VERUS_BUILD: missing registered cache recovery")?;
    if !crate::verified_bindings::unique_method(recovery.len()) {
        return Err("E_VERUS_BUILD: ambiguous registered cache recovery".into());
    }
    let recovery = recovery.pop().ok_or("missing registered cache recovery")?;
    let rustflags = vec![
        "-Zbinary-dep-depinfo".to_owned(),
        "-Zchecksum-hash-algorithm=sha256".to_owned(),
        "--extern".to_owned(),
        format!("vstd={}", verus.join("libvstd.rlib").display()),
        "-L".to_owned(),
        format!("dependency={}", verus.display()),
    ];
    let method = execution::Method {
        owner: config.owner.clone(),
        operation: config.operation.clone(),
        tool: "cargo-verus".into(),
        argv: vec![
            "build".into(),
            "-v".into(),
            "--fwd-verus-args-to".into(),
            "all".into(),
            "--locked".into(),
            "--manifest-path".into(),
            config.manifest.clone(),
            "--target-dir".into(),
            config.target.clone(),
            "--config".into(),
            format!(
                "build.rustflags={}",
                serde_json::to_string(&rustflags).map_err(|e| e.to_string())?
            ),
            "--message-format=json".into(),
            // Verus 报告没有目标标识，须防止并行编译插入其他库的产物记录。
            // Cargo 专用参数须在 Verus 相关 Cargo 参数之后。
            "--jobs".into(),
            "1".into(),
            "--".into(),
            "--import".into(),
            format!("vstd={}", verus.join("vstd.vir").display()),
            "--no-cheating".into(),
            "--no-external-by-default".into(),
            "--num-threads".into(),
            "2".into(),
            "--output-json".into(),
            "-Zchecksum-hash-algorithm=sha256".into(),
        ],
        output_contract: None,
    };
    let mut environment = inherited.clone();
    environment.insert(
        "RUSTUP_TOOLCHAIN".into(),
        config.rust_toolchain.clone().into(),
    );
    environment.insert("RUSTC_BOOTSTRAP".into(), "1".into());
    let mut tools = BTreeMap::new();
    for name in [
        "cargo-verus",
        "verus",
        "rust_verify",
        "z3",
        "libvstd.rlib",
        "vstd.vir",
    ] {
        let file = verus.join(name);
        tools.insert(file.clone(), file_identity(&file)?);
    }
    tools.insert(executable.clone(), file_identity(&executable)?);
    let required = config
        .library
        .sources
        .iter()
        .map(|p| profile::path(root, p, b""))
        .collect::<Result<Vec<_>, _>>()?;
    let mut inputs = BTreeMap::new();
    for source in required.iter().chain([
        &manifest,
        &profile::path(root, &config.library.manifest, b"")?,
        &profile::path(root, declaration, b".chrono-harness/ci/")?,
    ]) {
        inputs.insert(
            source.to_string_lossy().into_owned(),
            file_identity(source)?,
        );
    }
    let key = crate::codec::digest(&(
        crate::files::sha256(&raw),
        &tools,
        &inputs,
        &method.argv,
        &recovery,
    ))?;
    let operation = execution::run_operation(
        root,
        &directory,
        0,
        &method,
        &executable,
        &environment,
        &mut *stdout,
        &mut *stderr,
    )?;
    persist(&directory.join("operation.json"), &operation)?;
    compiler_status(operation.exit_code, |code| BuildFailure {
        message: "E_VERUS_BUILD: official compiler process failed".into(),
        exit_code: Some(code),
    })?;
    let output = bounded(&root.join(&operation.stdout.path))?;
    let errors = bounded(&root.join(&operation.stderr.path))?;
    stream_matches(root, &operation.stdout, &output)?;
    stream_matches(root, &operation.stderr, &errors)?;
    let cache = target.join(".chrono-verus-proof.json");
    let prior = bounded(&cache)
        .ok()
        .and_then(|bytes| serde_json::from_slice::<Proof>(&bytes).ok());
    let library_manifest = profile::path(root, &config.library.manifest, b"")?;
    let library_source = profile::path(root, &config.library.source, b"")?;
    let binary_source = profile::path(root, &config.binary.source, b"")?;
    let targets = BuildTargets {
        library: TargetIdentity {
            manifest: library_manifest
                .to_str()
                .ok_or("non UTF-8 library manifest")?
                .into(),
            source: library_source
                .to_str()
                .ok_or("non UTF-8 library source")?
                .into(),
            name: config.library.target.clone(),
        },
        binary: TargetIdentity {
            manifest: manifest.to_str().ok_or("non UTF-8 binary manifest")?.into(),
            source: binary_source
                .to_str()
                .ok_or("non UTF-8 binary source")?
                .into(),
            name: config.binary.target.clone(),
        },
        published: profile::path(root, &config.binary.published, b"")?
            .to_str()
            .ok_or("non UTF-8 binary")?
            .into(),
    };
    let decoded = records(&output, &config.output_contract)?;
    if !cargo::complete_records(&decoded, &targets) {
        return Err("E_VERUS_BUILD: missing or invalid complete original build result".into());
    }
    let mut library = None;
    let mut binary = None;
    let mut reused = false;
    for record in decoded {
        match record {
            Record::Cargo(Cargo::Artifact(artifact)) => {
                if selected(
                    &artifact,
                    &library_manifest,
                    &library_source,
                    &config.library.target,
                    "lib",
                ) {
                    let original: Result<(Vec<Identity>, Vec<u8>), String> = (|| {
                        let (dependency, outputs) = library_paths(root, &config, &artifact)?;
                        let metadata = bind_dependency(
                            &library_manifest,
                            &dependency,
                            &outputs,
                            &required,
                            SourcePaths::Literal,
                        )?;
                        let identities = outputs
                            .iter()
                            .map(|p| identity(p))
                            .collect::<Result<Vec<_>, _>>()?;
                        if !cargo::same_identities(&identities, &identities) {
                            return Err("E_VERUS_BUILD: invalid library identities".into());
                        }
                        prior_for_reuse(artifact.fresh, prior.as_ref(), |proof| {
                            validate_prior(
                                root,
                                &config,
                                proof,
                                &key,
                                &metadata,
                                &identities,
                                &method,
                                &executable,
                                &targets,
                            )
                        })?;
                        Ok((identities, metadata))
                    })(
                    );
                    let (identities, metadata) = match original {
                        Ok(observation) => observation,
                        Err(error) => {
                            save_rejection(
                                artifact.fresh,
                                can_recover,
                                error,
                                |error| {
                                    persist(
                                        &directory.join("cache-rejected.json"),
                                        &serde_json::json!({"error":error,"operation":operation,"recovery_operation":recovery.operation}),
                                    )
                                },
                                || {
                                    preserve_if_present(
                                        &cache,
                                        &directory.join("rejected-proof.json"),
                                    )
                                },
                                || library_paths(root, &config, &artifact).ok(),
                                |dependency| {
                                    preserve_if_present(
                                        &dependency,
                                        &directory.join("rejected-dependency.d"),
                                    )
                                },
                                |output| {
                                    let name =
                                        output.file_name().ok_or("missing library filename")?;
                                    preserve_if_present(output, &directory.join(name))
                                },
                            )?;
                            let search = environment
                                .get(std::ffi::OsStr::new("PATH"))
                                .and_then(|s| s.to_str());
                            let cargo =
                                crate::files::resolve_program(root, &recovery.tool, search)?;
                            let recovered = execution::run_operation(
                                root,
                                &directory,
                                1,
                                &recovery,
                                &cargo,
                                &environment,
                                &mut *stdout,
                                &mut *stderr,
                            )?;
                            persist(&directory.join("recovery.json"), &recovered)?;
                            return retry_once(
                                recovered.exit_code,
                                |allowed| {
                                    build_attempt(
                                        root,
                                        declaration,
                                        inherited,
                                        stdout,
                                        stderr,
                                        allowed,
                                    )
                                },
                                |code| BuildFailure {
                                    message: "E_VERUS_BUILD: registered cache recovery failed"
                                        .into(),
                                    exit_code: Some(code),
                                },
                            );
                        }
                    };
                    reused = artifact.fresh;
                    library = Some((artifact, identities, metadata));
                } else if selected(
                    &artifact,
                    &manifest,
                    &binary_source,
                    &config.binary.target,
                    "bin",
                ) {
                    let published = profile::path(root, &config.binary.published, b"")?;
                    let expected = published.to_str().ok_or("non UTF-8 binary path")?;
                    if !cargo::binary_shape(&artifact, expected) {
                        return Err(
                            "E_VERUS_BUILD: published binary differs from the registered target"
                                .into(),
                        );
                    }
                    let observed = identity(&published)?;
                    if !cargo::same_identity(&observed, &observed) {
                        return Err("E_VERUS_BUILD: invalid binary identity".into());
                    }
                    binary = Some(observed);
                }
            }
            _ => {}
        }
    }
    let (artifact, libraries, dependency) =
        library.ok_or("E_VERUS_BUILD: missing proved library")?;
    let binary = binary.ok_or("E_VERUS_BUILD: missing final binary")?;
    bind_final_binary(root, &config, &manifest, &binary, &libraries)?;
    for (source, before) in &inputs {
        let after = file_identity(Path::new(source))?;
        if !cargo::content_matches(&after.0, after.1, &before.0, before.1) {
            return Err("E_VERUS_BUILD: source changed during compilation".into());
        }
    }
    for (tool, before) in &tools {
        let after = file_identity(tool)?;
        if !cargo::content_matches(&after.0, after.1, &before.0, before.1) {
            return Err("E_VERUS_BUILD: compiler tool changed during compilation".into());
        }
    }
    cache_write(reused, || {
        let proof = Proof {
            schema: "chrono-library-proof/v1".into(),
            inputs: key,
            operation: operation.clone(),
            stdout: String::from_utf8(output).map_err(|e| e.to_string())?,
            stderr: errors,
            artifact,
            libraries: libraries.clone(),
            dependency: String::from_utf8(dependency).map_err(|e| e.to_string())?,
        };
        persist(&cache, &proof)
    })?;
    let admission = Admission {
        schema: "chrono-proved-build-admission/v1",
        proof_cache: identity(&cache)?,
        library: libraries,
        binary,
        proof_reused: reused,
    };
    writeln!(
        stdout,
        "{}",
        serde_json::to_string(&admission).map_err(|e| e.to_string())?
    )
    .map_err(|e| e.to_string())?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ccf08b69ca5b7a15b18f8b21bd4f713cb35c236b86d24926a396c516deae970a Adapt retained JSON, native executable and cwd paths, operation_record_matches, stream reads and Cargo decoding to prior.
fn validate_prior(
    root: &Path,
    config: &Config,
    proof: &Proof,
    key: &str,
    dependency: &[u8],
    libraries: &Vec<Identity>,
    method: &execution::Method,
    executable: &Path,
    targets: &BuildTargets,
) -> Result<(), String> {
    let process = &proof.operation;
    prior(
        &proof.schema,
        &proof.inputs,
        key,
        process.exit_code,
        proof.artifact.fresh,
        proof.dependency.as_bytes(),
        dependency,
        &proof.libraries,
        libraries,
        || {
            let mut argv = vec![
                executable
                    .to_str()
                    .ok_or("non UTF-8 compiler executable")?
                    .to_owned(),
            ];
            argv.extend(method.argv.iter().cloned());
            Ok(crate::verified_bindings::operation_record_matches(
                &process.tool,
                &method.tool,
                &process.argv,
                &argv,
                &process.cwd,
                root.to_str().ok_or("non UTF-8 host root")?,
                process.pid,
                process.exit_code,
            ))
        },
        &process.executable_sha256,
        || file_identity(executable).map(|i| i.0),
        &process.operation,
        &config.operation,
        process.reused_from.is_some(),
        || stream_matches(root, &process.stdout, proof.stdout.as_bytes()),
        || stream_matches(root, &process.stderr, &proof.stderr),
        || records(proof.stdout.as_bytes(), &config.output_contract),
        targets,
        &proof.artifact,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 342c2a154b615206cf9bf64e61cf4229b6727158f7fef91aaf1a6a36fa12173d Scan native dependency files and compare artifacts using verified filename, count and presence decisions.
fn bind_final_binary(
    root: &Path,
    config: &Config,
    manifest: &Path,
    binary: &Identity,
    libraries: &[Identity],
) -> Result<(), String> {
    let directory = profile::path(root, &config.target, b"")?.join("debug/deps");
    let mut found = false;
    let mut required = vec![profile::path(root, &config.binary.source, b"")?];
    required.extend(libraries.iter().map(|file| PathBuf::from(&file.path)));
    let mut count = 0;
    for entry in fs::read_dir(&directory).map_err(|e| e.to_string())? {
        let path = entry.map_err(|e| e.to_string())?.path();
        let output = path.with_extension("");
        let (next, present) = next_dependency(
            count,
            path.file_name().and_then(|s| s.to_str()).map(str::as_bytes),
            config.binary.dependency_prefix.as_bytes(),
            || output.is_file(),
        )?;
        count = next;
        if !present {
            continue;
        }
        let observed = identity(&output)?;
        found = bind_output(found, cargo::same_content(&observed, binary), || {
            bind_dependency(manifest, &path, &[output], &required, SourcePaths::Literal).map(|_| ())
        })?;
    }
    final_original(found).map_err(String::from)
}

#[cfg(verus_keep_ghost)]
use super::artifact_identity::{equal_bytes, equal_text};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity::{equal_bytes, equal_text};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{self as cargo};

verus! {
#[verifier::prophetic]
pub open spec fn output_saved<T,O:Fn(&T)->Result<(),String>>(output:O,file:&T) -> bool {
    exists|ok:Result<(),String>| ok.is_ok() && output.ensures((file,),ok)
}

pub fn save_rejection<D,T,M,C,L,P,O>(fresh:bool,available:bool,reason:String,
    marker:M,cache:C,paths:L,dependency:P,output:O) -> (out:Result<(),String>)
    where M:FnOnce(String)->Result<(),String>,C:FnOnce()->Result<(),String>,
        L:FnOnce()->Option<(D,Vec<T>)>,P:FnOnce(D)->Result<(),String>,O:Fn(&T)->Result<(),String>,
    requires marker.requires((reason,)),cache.requires(()),paths.requires(()),
        forall|d:D| dependency.requires((d,)),forall|t:&T| output.requires((t,)),
    ensures if !fresh || !available {out==Err(reason)} else {
        (out.is_err() && marker.ensures((reason,),out)) ||
        (marker.ensures((reason,),Ok::<(),String>(())) && (
            (out.is_err() && cache.ensures((),out)) ||
            (cache.ensures((),Ok::<(),String>(())) && (
                (out==Ok(()) && paths.ensures((),None::<(D,Vec<T>)>)) ||
                (exists|d:D,files:Vec<T>| #[trigger] paths.ensures((),Some((d,files))) &&
                    ((out.is_err() && dependency.ensures((d,),out)) ||
                    (dependency.ensures((d,),Ok::<(),String>(())) &&
                    if out.is_ok() {
                        forall|i:int| 0<=i<files.len() ==> #[trigger] output_saved(output,&files@[i])
                    } else {
                        exists|i:int| 0<=i<files.len() && #[trigger] output.ensures((&files@[i],),out) &&
                            forall|j:int| 0<=j<i ==> #[trigger] output_saved(output,&files@[j])
                    })))
            ))
        ))
    },
{
    let error=retry_allowed(fresh,available,reason)?;
    marker(error)?;
    cache()?;
    let Some((d,files))=paths() else {return Ok(());};
    dependency(d)?;
    save_outputs(&files,output)
}

fn save_outputs<T,O:Fn(&T)->Result<(),String>>(files:&Vec<T>,output:O) -> (out:Result<(),String>)
    requires forall|t:&T| output.requires((t,)),
    ensures if out.is_ok() {
        forall|i:int| 0<=i<files.len() ==> #[trigger] output_saved(output,&files@[i])
    } else {
        exists|i:int| 0<=i<files.len() && #[trigger] output.ensures((&files@[i],),out) &&
            forall|j:int| 0<=j<i ==> #[trigger] output_saved(output,&files@[j])
    },
{
    let mut i=0;
    while i<files.len()
        invariant i<=files.len(),forall|t:&T| output.requires((t,)),
            forall|j:int| 0<=j<i ==> #[trigger] output_saved(output,&files@[j]),
        decreases files.len()-i,
    {
        let result=output(&files[i]);
        assert(output.ensures((&files@[i as int],),result));
        if result.is_err() {return result;}
        assert(exists|ok:Result<(),String>| ok.is_ok() && output.ensures((&files@[i as int],),ok));
        i+=1;
    }
    Ok(())
}

pub fn finish_directory<T,E,K,C>(temp:T,result:Result<(),E>,rejected:bool,keep:K,close:C)
    -> (out:Result<(),E>)
    where K:FnOnce(T,Result<(),E>,&'static str)->Result<(),E>,C:FnOnce(T)->Result<(),E>,
    requires forall|s:&'static str| keep.requires((temp,result,s)),close.requires((temp,)),
    ensures if result.is_err() {keep.ensures((temp,result,"failed"),out)}
        else if rejected {keep.ensures((temp,result,"recovered"),out)} else {close.ensures((temp,),out)},
{
    if cargo::retain_attempt(result.is_ok(),rejected) {
        let status=if result.is_ok() {"recovered"} else {"failed"};
        keep(temp,result,status)
    } else {close(temp)}
}

pub fn prior_for_reuse<P,V:FnOnce(P)->Result<(),String>>(fresh:bool,prior:Option<P>,validate:V)
    -> (out:Result<(),String>)
    requires forall|p:P| validate.requires((p,)),
    ensures if !fresh {out==Ok(())} else {match prior {
        None=>out.is_err() && out->Err_0@=="E_VERUS_BUILD: fresh library has no retained original proof"@,
        Some(p)=>validate.ensures((p,),out),
    }},
{
    if !fresh {return Ok(());}
    match prior {
        None=>Err("E_VERUS_BUILD: fresh library has no retained original proof".to_string()),
        Some(p)=>validate(p),
    }
}

pub fn cache_write<E,F:FnOnce()->Result<(),E>>(reused:bool,write:F) -> (out:Result<(),E>)
    requires write.requires(()),
    ensures if reused {out==Ok(())} else {write.ensures((),out)},
{
    if reused {return Ok(());}
    write()
}

pub fn compiler_status<E,F:FnOnce(i32)->E>(exit:i32,error:F) -> (out:Result<(),E>)
    requires error.requires((exit,)),
    ensures if exit==0 {out==Ok(())} else {out.is_err() && error.ensures((exit,),out->Err_0)},
{
    if exit!=0 {return Err(error(exit));}
    Ok(())
}

pub fn next_dependency<F:FnOnce()->bool>(count:usize,name:Option<&[u8]>,prefix:&[u8],present:F)
    -> (out:Result<(usize,bool),&'static str>)
    requires present.requires(()),
    ensures if name.is_none() || !cargo::dependency_name(name.unwrap()@,prefix@) {out==Ok((count,false))}
        else if count>=4096 {out==Err("E_VERUS_BUILD: compiler output inventory exceeds its registered bound")}
        else {out.is_ok() && out->Ok_0.0==count+1 && present.ensures((),out->Ok_0.1)},
{
    let Some(bytes)=name else {return Ok((count,false));};
    if !cargo::selected_dependency(bytes,prefix) {return Ok((count,false));}
    let next=count_output(count)?;
    Ok((next,present()))
}

pub fn retained_result(result:Result<(),(String,Option<i32>)>,retained:Result<(),String>,path:&str)
    -> (out:Result<(),(String,Option<i32>)>)
    ensures match result {
        Ok(())=>match retained {Ok(())=>out==Ok(()),Err(e)=>out==Err((e,None))},
        Err((message,code))=>out.is_err() && out->Err_0.1==code && out->Err_0.0@==match retained {
            Ok(())=>message@+"; original: "@+path@,
            Err(e)=>message@+"; original retention failed: "@+e@+"; preserve "@+path@,
        },
    },
{
    match result {
        Ok(())=>match retained {Ok(())=>Ok(()),Err(e)=>Err((e,None))},
        Err((mut message,code))=>{
            match retained {
                Ok(())=>message.push_str("; original: "),
                Err(e)=>{
                    message.push_str("; original retention failed: ");
                    message.push_str(e.as_str());
                    message.push_str("; preserve ");
                },
            }
            message.push_str(path);
            Err((message,code))
        },
    }
}

pub fn retry_allowed(fresh:bool,available:bool,reason:String) -> (out:Result<String,String>)
    ensures out==if fresh && available {Ok(reason)} else {Err(reason)},
{
    match cargo::recovery(fresh,false,available) {
        cargo::Recovery::Rebuild=>Ok(reason),
        _=>Err(reason),
    }
}

pub fn retry_once<E,F:FnOnce(bool)->Result<(),E>,D:FnOnce(i32)->E>(exit:i32,retry:F,describe:D)
    -> (out:Result<(),E>)
    requires retry.requires((false,)),describe.requires((exit,)),
    ensures if exit==0 {retry.ensures((false,),out)}
        else {out.is_err() && describe.ensures((exit,),out->Err_0)},
{
    if exit!=0 {return Err(describe(exit));}
    retry(false)
}

pub fn count_output(prior:usize) -> (out:Result<usize,&'static str>)
    ensures if prior<4096 {out.is_ok() && out->Ok_0==prior+1}
        else {out==Err("E_VERUS_BUILD: compiler output inventory exceeds its registered bound")},
{
    if prior<usize::MAX && cargo::output_inventory_within_bound(prior+1) {return Ok(prior+1);}
    Err("E_VERUS_BUILD: compiler output inventory exceeds its registered bound")
}

pub fn bind_output<E,F:FnOnce()->Result<(),E>>(found:bool,same:bool,bind:F) -> (out:Result<bool,E>)
    requires bind.requires(()),
    ensures if !same {out==Ok(found)} else {match out {
        Ok(done)=>done && bind.ensures((),Ok::<(),E>(())),
        Err(e)=>bind.ensures((),Err::<(),E>(e)),
    }},
{
    if !same {return Ok(found);}
    bind()?;
    Ok(true)
}

pub fn final_original(found:bool)->(out:Result<(),&'static str>)
    ensures out==if found {Ok(())} else {Err("E_VERUS_BUILD: final binary has no matching compiler checksum original")},
{
    if !found {return Err("E_VERUS_BUILD: final binary has no matching compiler checksum original");}
    Ok(())
}


pub fn decoded_record<E,F: FnOnce() -> Result<cargo::Cargo,E>>(result:Option<bool>, parse:F)
    -> (out:Result<cargo::Record,E>)
    requires parse.requires(()),
    ensures match result {
        Some(valid) => out == Ok(cargo::Record::Proof(valid)),
        None => match out {
            Ok(cargo::Record::Cargo(record)) => parse.ensures((),Ok::<cargo::Cargo,E>(record)),
            Err(e) => parse.ensures((),Err::<cargo::Cargo,E>(e)),
            _ => false,
        },
    },
{
    match result {
        Some(valid) => Ok(cargo::Record::Proof(valid)),
        None => Ok(cargo::Record::Cargo(parse()?)),
    }
}

pub fn original_stream<R: FnOnce() -> Result<(), String>>(
    digest:&str, length:u64, recorded:&str, size:u64, resolve:R,
) -> (out:Result<(),String>)
    requires resolve.requires(()),
    ensures if digest@ == recorded@ && length == size { resolve.ensures((),out) }
        else { out.is_err() && out->Err_0@ == "E_VERUS_BUILD: original stream identity differs"@ },
{
    if !cargo::content_matches(digest,length,recorded,size) {
        return Err("E_VERUS_BUILD: original stream identity differs".to_string());
    }
    resolve()
}

pub fn read_original<F,E>(regular: bool, length: u64, read: F, oversized: E)
    -> (out: Result<Vec<u8>,E>)
    where F: FnOnce(u64) -> Result<Vec<u8>,E>,
    requires read.requires((8_388_609u64,)),
    ensures if !regular || length > 8_388_608 { out == Err(oversized) }
        else {
            (read.ensures((8_388_609u64,),out) && (out.is_err() || out->Ok_0.len() <= 8_388_608))
            || (out == Err(oversized) && exists|bytes:Vec<u8>|
                #[trigger] read.ensures((8_388_609u64,),Ok::<Vec<u8>,E>(bytes)) && bytes.len() > 8_388_608)
        },
{
    if !cargo::bounded_original(regular,length) { return Err(oversized); }
    let bytes = read(8_388_609)?;
    if !cargo::bounded_original(true,bytes.len() as u64) { return Err(oversized); }
    Ok(bytes)
}

pub fn preserve_original<E,F: FnOnce() -> Result<(),E>>(probe: Result<(),(bool,E)>, copy: F)
    -> (out: Result<(),E>)
    requires copy.requires(()),
    ensures match probe {
        Ok(()) => copy.ensures((),out),
        Err((true,_)) => out == Ok(()),
        Err((false,e)) => out == Err(e),
    },
{
    let present = match probe {
        Ok(()) => Ok(true),
        Err((true,_)) => Ok(false),
        Err((false,e)) => Err(e),
    };
    preserve(present, copy)
}

pub fn required_library<T>(paths: Option<T>) -> (out: Result<T,&'static str>)
    ensures out == match paths {
        None => Err("E_VERUS_BUILD: compiler library filenames do not match the registered target"),
        Some(found) => Ok(found),
    },
{
    match paths {
        None => Err("E_VERUS_BUILD: compiler library filenames do not match the registered target"),
        Some(found) => Ok(found),
    }
}

pub fn preserve<E,F: FnOnce() -> Result<(),E>>(present: Result<bool,E>, copy: F) -> (out: Result<(),E>)
    requires copy.requires(()),
    ensures match present {
        Err(e) => out == Err(e), Ok(false) => out == Ok(()), Ok(true) => copy.ensures((),out),
    },
{
    if present? { copy() } else { Ok(()) }
}

/// Never admit a proof for an empty file or proceed to source matching after a rejected verdict.
pub fn proof_original<Q,S,E>(original:String, regular:bool, length:u64, rows:Q, sources:S,
    missing:E, rejected:E) -> (out: Result<String,E>)
    where Q: FnOnce(&String) -> Result<Vec<Option<bool>>,E>, S: FnOnce() -> Result<(),E>,
    requires forall|s:&String| rows.requires((s,)), sources.requires(()),
    ensures if !regular || length == 0 { out == Err(missing) }
        else {
            (out.is_err() && rows.ensures((&original,),Err::<Vec<Option<bool>>,E>(out->Err_0)))
            || exists|v:Vec<Option<bool>>| #[trigger] rows.ensures((&original,),Ok::<Vec<Option<bool>>,E>(v))
                && if v.len() != 1 || v@[0] != Some(true) { out == Err(rejected) }
                   else { match out {
                       Err(e) => sources.ensures((),Err::<(),E>(e)),
                       Ok(text) => text == original && sources.ensures((),Ok::<(),E>(())),
                   } }
        },
{
    if !cargo::nonempty_artifact(regular,length) { return Err(missing); }
    let results = rows(&original)?;
    if !cargo::one_successful_proof(&results) { return Err(rejected); }
    sources()?;
    Ok(original)
}

pub open spec fn agrees(record:&cargo::Record, targets:&cargo::BuildTargets, original:&cargo::Artifact) -> bool {
    match record {
        cargo::Record::Cargo(cargo::Cargo::Artifact(artifact)) =>
            cargo::target_matches(artifact,&targets.library,"lib"@) ==> cargo::matching_artifact(artifact,original),
        _ => true,
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Retained { Incomplete, Mismatch, Valid }

pub fn retained_records(records:&Vec<cargo::Record>, targets:&cargo::BuildTargets, original:&cargo::Artifact)
    -> (out: Retained)
    ensures
        (out is Incomplete) == (cargo::trace(records@,targets) != Some(4u8)),
        (out is Valid) == (cargo::trace(records@,targets) == Some(4u8)
            && forall|i:int| 0 <= i < records.len() ==> agrees(&records@[i],targets,original)),
        out is Mismatch ==> exists|i:int| 0 <= i < records.len() && !agrees(&records@[i],targets,original),
{
    if !cargo::complete_records(records,targets) { return Retained::Incomplete; }
    let mut i = 0;
    while i < records.len()
        invariant i <= records.len(), cargo::trace(records@,targets) == Some(4u8),
            forall|j:int| 0 <= j < i ==> agrees(&records@[j],targets,original),
        decreases records.len()-i,
    {
        if let cargo::Record::Cargo(cargo::Cargo::Artifact(artifact)) = &records[i] {
            if cargo::target_selected(artifact,&targets.library,"lib") && !cargo::same_artifact(artifact,original) {
                assert(!agrees(&records@[i as int],targets,original));
                return Retained::Mismatch;
            }
        }
        assert(agrees(&records@[i as int],targets,original));
        i += 1;
    }
    Retained::Valid
}

/// Preserve the first rejected observation. No record decoder can repair a failed stream.
pub fn prior<P,D,O,E,R>(
    schema:&str, inputs:&str, key:&str, exit:i32, fresh:bool, saved:&[u8], dependency:&[u8],
    library:&Vec<cargo::Identity>, current:&Vec<cargo::Identity>, process:P,
    compiler:&str, digest:D, operation:&str, expected:&str, reused:bool,
    stdout:O, stderr:E, decode:R, targets:&cargo::BuildTargets, artifact:&cargo::Artifact,
) -> (out:Result<(),String>)
    where P:FnOnce()->Result<bool,String>, D:FnOnce()->Result<String,String>,
        O:FnOnce()->Result<(),String>, E:FnOnce()->Result<(),String>,
        R:FnOnce()->Result<Vec<cargo::Record>,String>,
    requires process.requires(()), digest.requires(()), stdout.requires(()), stderr.requires(()), decode.requires(()),
    ensures
        if schema@ != "chrono-library-proof/v1"@ || inputs@ != key@ || exit != 0 || fresh
            || saved@ != dependency@ || !cargo::matching_identities(library@,current@) {
            out.is_err() && out->Err_0@ == "E_VERUS_BUILD: retained proof inputs or library bytes differ"@
        } else {
            (out.is_err() && process.ensures((),Err::<bool,String>(out->Err_0)))
            || (process.ensures((),Ok::<bool,String>(false)) && process_error(out))
            || (process.ensures((),Ok::<bool,String>(true)) && (
                (out.is_err() && digest.ensures((),Err::<String,String>(out->Err_0)))
                || exists|hash:String| #[trigger] digest.ensures((),Ok::<String,String>(hash)) &&
                    if compiler@ != hash@ || operation@ != expected@ || reused { process_error(out) }
                    else {
                        (out.is_err() && stdout.ensures((),out))
                        || (stdout.ensures((),Ok::<(),String>(())) && (
                            (out.is_err() && stderr.ensures((),out))
                            || (stderr.ensures((),Ok::<(),String>(())) && (
                                (out.is_err() && decode.ensures((),Err::<Vec<cargo::Record>,String>(out->Err_0)))
                                || exists|rows:Vec<cargo::Record>|
                                    #[trigger] decode.ensures((),Ok::<Vec<cargo::Record>,String>(rows)) &&
                                    if cargo::trace(rows@,targets) != Some(4u8) {
                                        out.is_err() && out->Err_0@ == "E_VERUS_BUILD: retained proof has no complete original result"@
                                    } else if forall|i:int| 0 <= i < rows.len() ==> agrees(&rows@[i],targets,artifact) {
                                        out == Ok(())
                                    } else {
                                        out.is_err() && out->Err_0@ == "E_VERUS_BUILD: retained library does not match original Cargo output"@
                                    }
                            ))
                        ))
                    }
            ))
        },
{
    if !cargo::retained_header(schema,inputs,key,exit,fresh,saved,dependency)
        || !cargo::same_identities(library,current) {
        return Err("E_VERUS_BUILD: retained proof inputs or library bytes differ".to_string());
    }
    if !process()? || !equal_text(compiler,digest()?.as_str()) || !equal_text(operation,expected) || reused {
        return Err("E_VERUS_BUILD: retained compiler process identity differs".to_string());
    }
    stdout()?;
    stderr()?;
    let rows = decode()?;
    match retained_records(&rows,targets,artifact) {
        Retained::Incomplete => Err("E_VERUS_BUILD: retained proof has no complete original result".to_string()),
        Retained::Mismatch => Err("E_VERUS_BUILD: retained library does not match original Cargo output".to_string()),
        Retained::Valid => Ok(()),
    }
}

pub open spec fn process_error(out:Result<(),String>) -> bool {
    out.is_err() && out->Err_0@ == "E_VERUS_BUILD: retained compiler process identity differs"@
}

pub enum SourcePaths { Literal, Resolved }

pub fn source_path<T,F:FnOnce()->T,R:FnOnce()->Result<T,String>>(literal:bool, direct:F, resolve:R)
    -> (out:Result<T,String>)
    requires direct.requires(()), resolve.requires(()),
    ensures if literal { out.is_ok() && direct.ensures((),out->Ok_0) } else { resolve.ensures((),out) },
{
    if literal { Ok(direct()) } else { resolve() }
}

pub fn check_alias<F:FnOnce()->Result<(bool,std::cmp::Ordering),String>>(lexical:std::cmp::Ordering, inspect:F)
    -> (out:Result<(),String>)
    requires inspect.requires(()),
    ensures if lexical == std::cmp::Ordering::Equal { out == Ok(()) } else {
        (out.is_err() && inspect.ensures((),Err::<(bool,std::cmp::Ordering),String>(out->Err_0))) ||
        exists|pair:(bool,std::cmp::Ordering)| #[trigger] inspect.ensures((),Ok::<(bool,std::cmp::Ordering),String>(pair)) &&
            if pair == (true,std::cmp::Ordering::Equal) { out == Ok(()) }
            else { out.is_err() && out->Err_0@ == "native compiler header names another dependency file"@ }
    },
{
    if let NativeHeader::InspectAlias = native_header(lexical,None) {
        if let NativeHeader::Reject = native_header(lexical,Some(inspect()?)) {
            return Err("native compiler header names another dependency file".to_string());
        }
    }
    Ok(())
}

pub fn owner_sources<R,N,P>(kind:&str, count:usize, read:R, native:N, proof_files:P, unknown:String, mismatch:String)
    -> (out:Result<(),String>)
    where R:FnOnce()->Result<Vec<u8>,String>, N:FnOnce(Vec<u8>)->Result<bool,String>, P:FnOnce(Vec<u8>)->Result<bool,String>,
    requires read.requires(()), forall|v:Vec<u8>| native.requires((v,)),
        forall|v:Vec<u8>| proof_files.requires((v,)),
    ensures if count == 0 { out.is_err() && out->Err_0@ == "no source files declared"@ } else {
        (out.is_err() && read.ensures((),Err::<Vec<u8>,String>(out->Err_0))) ||
        exists|v:Vec<u8>| #[trigger] read.ensures((),Ok::<Vec<u8>,String>(v)) &&
            if kind@ == "native"@ {
                (out == Ok(()) && native.ensures((v,),Ok::<bool,String>(true))) ||
                (out == Err(mismatch) && native.ensures((v,),Ok::<bool,String>(false))) ||
                (out.is_err() && native.ensures((v,),Err::<bool,String>(out->Err_0)))
            } else if kind@ == "proof"@ {
                (out == Ok(()) && proof_files.ensures((v,),Ok::<bool,String>(true))) ||
                (out == Err(mismatch) && proof_files.ensures((v,),Ok::<bool,String>(false))) ||
                (out.is_err() && proof_files.ensures((v,),Err::<bool,String>(out->Err_0)))
            } else { out == Err(unknown) }
    },
{
    proof { reveal_strlit("native"); reveal_strlit("proof"); assert("native"@.len() != "proof"@.len()); }
    let mode = match owner_source_mode(kind,count) {
        Some(m) => m,
        None => return Err("no source files declared".to_string()),
    };
    let bytes = read()?;
    let valid = match mode {
        OwnerSourceMode::Native => native(bytes)?,
        OwnerSourceMode::Proof => proof_files(bytes)?,
        OwnerSourceMode::Unknown => return Err(unknown),
    };
    if valid { Ok(()) } else { Err(mismatch) }
}

pub fn mark_source<F:Fn(usize)->bool>(seen:&mut Vec<bool>, same:F)
    requires forall|i:usize| i < old(seen).len() ==> same.requires((i,)),
    ensures final(seen).len() == old(seen).len(),
        forall|i:int| 0 <= i < old(seen).len() ==> if old(seen)@[i] { final(seen)@[i] }
            else { same.ensures((i as usize,),final(seen)@[i]) },
{
    let mut i = 0;
    while i < seen.len()
        invariant i <= seen.len() == old(seen).len(),
            forall|j:usize| j < old(seen).len() ==> same.requires((j,)),
            forall|j:int| i <= j < seen.len() ==> seen@[j] == old(seen)@[j],
            forall|j:int| 0 <= j < i ==> if old(seen)@[j] { seen@[j] }
                else { same.ensures((j as usize,),seen@[j]) },
        decreases seen.len() - i,
    {
        if !seen[i] { seen[i] = same(i); }
        i += 1;
    }
}

pub fn checked_dependency<F:FnOnce(&Vec<u8>)->Result<bool,String>>(raw:Vec<u8>, seen:&Vec<bool>, checksum:F)
    -> (out:Result<Vec<u8>,String>)
    requires forall|v:&Vec<u8>| checksum.requires((v,)),
    ensures if seen.len()==0 || exists|i:int| 0 <= i < seen.len() && !seen@[i] {
        out.is_err() && out->Err_0@ == "E_VERUS_BUILD: compiler source or binary checksums differ"@
    } else {
        (out == Ok(raw) && checksum.ensures((&raw,),Ok::<bool,String>(true))) ||
        (out.is_err() && (checksum.ensures((&raw,),Err::<bool,String>(out->Err_0))
            || (checksum.ensures((&raw,),Ok::<bool,String>(false)) &&
                out->Err_0@ == "E_VERUS_BUILD: compiler source or binary checksums differ"@)))
    },
{
    if !cargo::all_present(seen) || !checksum(&raw)? {
        return Err("E_VERUS_BUILD: compiler source or binary checksums differ".to_string());
    }
    Ok(raw)
}

pub enum OwnerSourceMode { Native, Proof, Unknown }

/// Empty source declarations fail before opening the requested dep-info.
pub fn owner_source_mode(kind: &str, count: usize) -> (mode: Option<OwnerSourceMode>)
    ensures mode.is_none() == (count == 0),
        match mode {
            Some(OwnerSourceMode::Native) => kind@ == "native"@,
            Some(OwnerSourceMode::Proof) => kind@ == "proof"@,
            Some(OwnerSourceMode::Unknown) => kind@ != "native"@ && kind@ != "proof"@,
            None => true,
        },
{
    if count == 0 { None }
    else if equal_text(kind, "native") { Some(OwnerSourceMode::Native) }
    else if equal_text(kind, "proof") { Some(OwnerSourceMode::Proof) }
    else { Some(OwnerSourceMode::Unknown) }
}

/// Path ordering is observed by std::path. Metadata and canonicalization come from the filesystem.
pub enum NativeHeader { InspectAlias, Accept, Reject }
pub fn native_header(lexical: std::cmp::Ordering, alias: Option<(bool, std::cmp::Ordering)>)
    -> (action: NativeHeader)
    ensures (action is Accept) == (lexical == std::cmp::Ordering::Equal
                || alias == Some((true, std::cmp::Ordering::Equal))),
        (action is InspectAlias) == (lexical != std::cmp::Ordering::Equal && alias.is_none()),
        (action is Reject) == (lexical != std::cmp::Ordering::Equal && alias.is_some()
                && alias != Some((true, std::cmp::Ordering::Equal))),
{
    match (lexical, alias) {
        (std::cmp::Ordering::Equal, _) | (_, Some((true, std::cmp::Ordering::Equal))) => NativeHeader::Accept,
        (_, None) => NativeHeader::InspectAlias,
        _ => NativeHeader::Reject,
    }
}

pub open spec fn compiler_has_path(paths: Seq<Vec<u8>>, name: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < paths.len() && (#[trigger] paths[i])@ == name
}

fn compiler_contains(paths: &[Vec<u8>], name: &[u8]) -> (found: bool)
    ensures found == compiler_has_path(paths@,name@),
{
    let mut i: usize = 0;
    while i < paths.len()
        invariant i <= paths.len(), forall|j:int| 0 <= j < i ==> (#[trigger] paths@[j])@ != name@,
        decreases paths.len() - i,
    {
        if equal_bytes(paths[i].as_slice(),name) { return true; }
        i += 1;
    }
    false
}

pub fn required_compiler_paths(paths: &[Vec<u8>], required: &[String]) -> (found: bool)
    ensures found == (required.len() > 0 && forall|i:int| 0 <= i < required.len()
        ==> compiler_has_path(paths@,vstd::utf8::encode_utf8((#[trigger] required@[i])@))),
{
    if required.len() == 0 { return false; }
    let mut i: usize = 0;
    while i < required.len()
        invariant i <= required.len(), required.len() > 0, forall|j:int| 0 <= j < i
            ==> compiler_has_path(paths@,vstd::utf8::encode_utf8((#[trigger] required@[j])@)),
        decreases required.len() - i,
    {
        if !compiler_contains(paths,required[i].as_str().as_bytes()) { return false; }
        i += 1;
    }
    true
}
}
