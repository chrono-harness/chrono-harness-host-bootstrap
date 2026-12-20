//! 原始构建报告的候选校验器；只读取 producer 声明和原字节，不启动其工具或选择可写环境。
#[cfg(verus_keep_ghost)]
use super::{
    artifact_identity::equal_text, bad_path_byte, host_path, same_name_list, stream_matches,
    text_list_equal,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity::equal_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{host_path, stream_matches, text_list_equal};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {
pub open spec fn declared_input(bytes: Seq<u8>, prefix: Seq<u8>) -> bool {
    bytes.len() > 0 && prefix.len() <= bytes.len()
        && (forall|i: int| 0 <= i < prefix.len() ==> bytes[i] == prefix[i])
        && forall|i: int| 0 <= i < bytes.len() ==> !bad_path_byte(bytes, i)
}

fn declared(path: &str, prefix: &[u8]) -> (out: Result<(), String>)
    ensures
        out.is_ok() == declared_input(path.spec_bytes(), prefix@),
        out.is_err() ==> out.unwrap_err()@ == "invalid original producer input path: "@ + path@,
{
    if !host_path(path.as_bytes(), prefix) {
        let mut message = "invalid original producer input path: ".to_string();
        message.push_str(path);
        return Err(message);
    }
    Ok(())
}

/// Reject aliases before reading. The caller owns the set of paths, source bytes and hashing.
pub fn original_stream<'a, C, R>(
    path: &'a str, expected_digest: &str, expected_size: u64, claim: C, read: R,
) -> (out: Result<(), String>)
    where C: FnOnce(&'a str) -> bool, R: FnOnce(&'a str) -> Result<(String, u64), String>
    requires claim.requires((path,)), read.requires((path,)),
    ensures
        if !declared_input(path.spec_bytes(), ".chrono-harness/state/".spec_bytes()) {
            out.is_err() && out.unwrap_err()@ == "invalid original producer input path: "@ + path@
        } else {
            (claim.ensures((path,), false) && out.is_err()
                && out.unwrap_err()@ == "duplicate original producer process stream"@)
            || (claim.ensures((path,), true)
                && exists|observed: Result<(String, u64), String>|
                    #[trigger] read.ensures((path,), observed) && match observed {
                        Err(message) => out == Err(message),
                        Ok((digest, size)) =>
                            if digest@ == expected_digest@ && size == expected_size {
                                out == Ok(())
                            } else {
                                out.is_err() && out.unwrap_err()@ == "original producer process stream differs"@
                            },
                    })
        },
{
    declared(path, ".chrono-harness/state/".as_bytes())?;
    if !claim(path) {
        return Err("duplicate original producer process stream".to_string());
    }
    let (digest, size) = read(path)?;
    if !stream_matches(digest.as_str(), expected_digest, size, expected_size) {
        return Err("original producer process stream differs".to_string());
    }
    Ok(())
}

pub fn recorded_value(actual: Option<&str>, expected: &str) -> (matches: bool)
    ensures matches == match actual { Some(text) => text@ == expected@, None => false },
{
    match actual { Some(text) => equal_text(text, expected), None => false }
}

/// The producer selects exactly the two bound executables. Its compiler
/// must be the recorded rustc, even if another compiler is available.
pub fn sdk_record(versions_match: bool, fields: usize, toolchain: Option<&str>,
    cargo: Option<&str>, rustc: Option<&str>, compiler: Option<&str>,
    expected_toolchain: &str, expected_cargo: &str, expected_rustc: &str) -> (valid: bool)
    ensures valid == (versions_match && fields == 4
        && toolchain.is_some() && toolchain.unwrap()@ == expected_toolchain@
        && cargo.is_some() && cargo.unwrap()@ == expected_cargo@
        && rustc.is_some() && rustc.unwrap()@ == expected_rustc@
        && compiler.is_some() && compiler.unwrap()@ == expected_rustc@),
{
    versions_match && fields == 4 && recorded_value(toolchain, expected_toolchain)
        && recorded_value(cargo, expected_cargo) && recorded_value(rustc, expected_rustc)
        && recorded_value(compiler, expected_rustc)
}

pub fn operation_record_matches(tool: &str, expected_tool: &str,
    argv: &Vec<String>, expected_argv: &Vec<String>, cwd: &str, expected_cwd: &str,
    pid: u32, exit_code: i32) -> (valid: bool)
    ensures valid <==> (tool@ == expected_tool@ && same_name_list(argv@, expected_argv@)
        && cwd@ == expected_cwd@ && pid > 0 && exit_code == 0),
{
    equal_text(tool, expected_tool) && text_list_equal(argv, expected_argv)
        && equal_text(cwd, expected_cwd) && pid > 0 && exit_code == 0
}
}

#[cfg(not(verus_keep_ghost))]
use crate::codec::json;
#[cfg(not(verus_keep_ghost))]
use crate::files::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::{
    bindings::{Declarations, NativePlatform},
    construction::Report,
    execution::{Method, methods, operation_argv},
    profile::Profile,
    source::SourceObservation,
    verified_bindings::{self as policy, BuildStatus, Executable},
};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

/// 所有者升级读取本宿主已安装工具的固定 producer；不执行其源码或 SDK。
#[cfg(not(verus_keep_ghost))]
pub fn validate_fixed_execution(
    root: &Path,
    environment: &crate::bindings::Environment,
    native: &NativePlatform,
    raw: &[u8],
) -> Result<Report, String> {
    let report: Report = crate::codec::decode(raw)?;
    if Path::new(&report.host_root) != root {
        return Err("fixed original producer belongs to another host".into());
    }
    let identity = report
        .source
        .as_ref()
        .ok_or("fixed original producer source is missing")?;
    let fixed = crate::source::Committed::new(
        root,
        environment,
        identity
            .commit
            .as_deref()
            .ok_or("fixed original producer commit is missing")?,
        identity
            .tree
            .as_deref()
            .ok_or("fixed original producer tree is missing")?,
    )?;
    let producer = Producer::read(&report.config, native, &|path| fixed.read(path))?;
    producer.validate(raw, &fixed.observation(), &|path| {
        crate::profile::read(root, path, b".chrono-harness/state/")
    })
}

#[cfg(not(verus_keep_ghost))]
pub struct Producer {
    pub profile: Profile,
    config: String,
    declarations: Declarations,
    registrations: BTreeMap<String, String>,
    methods: BTreeMap<String, Method>,
}

#[cfg(not(verus_keep_ghost))]
impl Producer {
    pub fn read(
        config: &str,
        native: &NativePlatform,
        input: &impl Fn(&str) -> Result<Vec<u8>, String>,
    ) -> Result<Self, String> {
        declared(config, b".chrono-harness/ci/")?;
        let raw = input(config)?;
        let profile = Profile::parse(&raw)?;
        declared(&profile.projects, b".chrono-harness/")?;
        declared(&profile.tool_bindings_registry, b".chrono-harness/ci/")?;
        let registry = input(&profile.tool_bindings_registry)?;
        let declarations = Declarations::parse(&raw, native, Some(&registry))?
            .ok_or("original producer requires executable bindings")?;
        let projects = input(&profile.projects)?;
        let mut registered = methods(&projects)?;
        let mut selected = BTreeMap::new();
        for name in profile.prerequisites.iter().chain(&profile.operations) {
            let mut rows = registered
                .remove(name)
                .ok_or_else(|| format!("unknown original producer operation: {name}"))?;
            if !policy::unique_method(rows.len()) {
                return Err(format!("ambiguous original producer operation: {name}"));
            }
            selected.insert(
                name.clone(),
                rows.pop().ok_or("missing original producer method")?,
            );
        }
        let paths = profile.registration_paths(config);
        let mut registrations = BTreeMap::new();
        for path in paths {
            declared(path, b".chrono-harness/")?;
            let hash = if path == config {
                sha256(&raw)
            } else if path == profile.projects {
                sha256(&projects)
            } else if path == profile.tool_bindings_registry {
                sha256(&registry)
            } else {
                sha256(&input(path)?)
            };
            if registrations.insert(path.to_owned(), hash).is_some() {
                return Err(format!("duplicate original producer input: {path}"));
            }
        }
        Ok(Self {
            profile,
            config: config.into(),
            declarations,
            registrations,
            methods: selected,
        })
    }

    /// 核原始源码、执行、SDK 选择与两流。安装集、owner stage 和发布事务由各自调用方另核。
    pub fn validate(
        &self,
        raw: &[u8],
        observed: &SourceObservation,
        stream: &impl Fn(&str) -> Result<Vec<u8>, String>,
    ) -> Result<Report, String> {
        let value = json(raw)?;
        let imported = value.get("provenance").is_some();
        let report: Report = serde_json::from_value(value).map_err(|error| error.to_string())?;
        let root = Path::new(&report.host_root);
        if !policy::original_header(
            &report.schema,
            matches!(report.status, BuildStatus::Passed),
            &report.config,
            &self.config,
            root.is_absolute(),
            imported,
            report.error.is_some(),
        ) {
            return Err("original producer header differs".into());
        }
        let source = report
            .source
            .as_ref()
            .ok_or("original producer source is missing")?;
        if !policy::original_source(source, observed)
            || !policy::immutable_producer(
                observed.commit.as_deref().unwrap_or("").as_bytes(),
                observed.tree.as_deref().unwrap_or("").as_bytes(),
            )
        {
            return Err("original producer clean source differs".into());
        }
        if report.registrations != self.registrations {
            return Err("original producer registrations differ".into());
        }
        let bindings = &self.declarations.tools;
        let executables: Vec<Executable> = serde_json::from_value(
            report
                .executables
                .clone()
                .ok_or("original producer executable bindings are missing")?,
        )
        .map_err(|error| error.to_string())?;
        if executables.len() != 2 {
            return Err("original producer executable bindings differ".into());
        }
        let mut selected = BTreeMap::new();
        let mut versions = BTreeMap::new();
        for ((name, binding), actual) in [("cargo", &bindings.cargo), ("rustc", &bindings.rustc)]
            .into_iter()
            .zip(&executables)
        {
            let expected = Executable {
                path: binding
                    .path
                    .as_ref()
                    .map(|path| root.join(path))
                    .unwrap_or_default()
                    .to_str()
                    .ok_or("non UTF-8 declared producer executable")?
                    .into(),
                sha256: binding.sha256.clone(),
                version: binding.version.clone(),
            };
            if !Path::new(&actual.path).is_absolute()
                || !policy::selected_matches(actual, &expected, binding.allow_relocation)
            {
                return Err(format!("original producer {name} binding differs"));
            }
            selected.insert(name, actual);
            versions.insert(name.to_owned(), binding.version.clone());
        }
        let selection = report
            .selection
            .as_ref()
            .and_then(serde_json::Value::as_object);
        let field = |name: &str| selection?.get(name)?.as_str();
        if !sdk_record(
            report.versions == versions,
            selection.map_or(0, |record| record.len()),
            field("toolchain"),
            field("cargo"),
            field("rustc"),
            field("compiler"),
            &self.profile.rust_toolchain,
            &selected["cargo"].path,
            &selected["rustc"].path,
        ) {
            return Err("original producer SDK selection differs".into());
        }
        let environment = |key: &str, expected: &str| -> Result<(), String> {
            if !recorded_value(
                report
                    .environment
                    .get(key)
                    .and_then(|value| value.as_deref()),
                expected,
            ) {
                return Err(format!("original producer environment differs: {key}"));
            }
            Ok(())
        };
        for (key, value) in [
            ("RUSTUP_TOOLCHAIN", self.profile.rust_toolchain.as_str()),
            ("RUSTC", &selected["rustc"].path),
            ("RUSTC_WRAPPER", ""),
            ("RUSTC_WORKSPACE_WRAPPER", ""),
        ] {
            environment(key, value)?;
        }
        if let Some(incremental) = self.profile.rust_incremental {
            environment("CARGO_INCREMENTAL", if incremental { "1" } else { "0" })?;
        }
        if report.host_environment != self.profile.host_environment {
            return Err("original producer host environment declaration differs".into());
        }
        if let Some(values) = &self.profile.host_environment {
            for (key, value) in values {
                if !policy::host_variable(key) {
                    return Err(format!("invalid original producer host variable: {key}"));
                }
                declared(value, b".chrono-harness/cache/")?;
                environment(
                    key,
                    root.join(value).to_str().ok_or("non UTF-8 producer home")?,
                )?;
            }
        }
        let expected = self
            .profile
            .prerequisites
            .iter()
            .chain(&self.profile.operations)
            .cloned()
            .collect();
        let actual = report
            .operations
            .iter()
            .map(|row| row.operation.clone())
            .collect();
        if !policy::text_list_equal(&actual, &expected) {
            return Err("original producer operations differ".into());
        }
        let mut paths = BTreeSet::new();
        for row in &report.operations {
            let method = &self.methods[&row.operation];
            let executable = if let Some(binding) = selected.get(method.tool.as_str()) {
                if !equal_text(&row.executable_sha256, &binding.sha256) {
                    return Err("original producer operation executable differs".into());
                }
                binding.path.clone()
            } else {
                let configured =
                    self.profile.tools.get(&method.tool).ok_or_else(|| {
                        format!("missing original producer tool: {}", method.tool)
                    })?;
                if !Path::new(configured).is_absolute() && configured.contains('/') {
                    root.join(configured)
                        .to_str()
                        .ok_or("non UTF-8 producer tool")?
                        .into()
                } else {
                    configured.clone()
                }
            };
            let argv = operation_argv(executable, method, Path::new(&row.stdout.path))?;
            if !policy::operation_record_matches(
                &row.tool,
                &method.tool,
                &row.argv,
                &argv,
                &row.cwd,
                &report.host_root,
                row.pid,
                row.exit_code,
            ) {
                return Err(format!(
                    "original producer operation execution differs: {}",
                    row.operation
                ));
            }
            for descriptor in [&row.stdout, &row.stderr] {
                original_stream(
                    &descriptor.path,
                    &descriptor.sha256,
                    descriptor.size,
                    |path| paths.insert(path),
                    |path| {
                        let bytes = stream(path)?;
                        Ok((sha256(&bytes), bytes.len() as u64))
                    },
                )?;
            }
        }
        Ok(report)
    }
}
