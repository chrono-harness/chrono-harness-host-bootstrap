//! 当前宿主启动配置与构建操作的预检；读取显式输入，通过登记判官解析方法，尚未运行构建操作。
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::artifact_identity::equal_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity::equal_text;

verus! {
pub fn guarded_input(named_owner: bool, state_input: bool) -> (guard: bool)
    ensures guard == (named_owner || state_input),
{
    ordinary_state_input(named_owner, state_input) || named_owner
}

pub fn inputs<'a>(config: &'a str, projects: &'a str, script: &'a str, registry: &'a str,
    upgrade: Option<&'a str>) -> (paths: Vec<&'a str>)
    ensures paths@ == match upgrade {
        Some(extra) => seq![config, projects, script, registry, extra],
        None => seq![config, projects, script, registry],
    },
{
    let mut paths = Vec::new();
    paths.push(config);
    paths.push(projects);
    paths.push(script);
    paths.push(registry);
    if let Some(extra) = upgrade { paths.push(extra); }
    paths
}

pub enum RegisteredBytes { Config, Projects, Registry, Read }

pub fn registered_bytes(path: &str, config: &str, projects: &str, registry: &str)
    -> (source: RegisteredBytes)
    ensures (source is Config) == (path@ == config@),
        (source is Projects) == (path@ != config@ && path@ == projects@),
        (source is Registry) == (path@ != config@ && path@ != projects@ && path@ == registry@),
        (source is Read) == (path@ != config@ && path@ != projects@ && path@ != registry@),
{
    if equal_text(path, config) { RegisteredBytes::Config }
    else if equal_text(path, projects) { RegisteredBytes::Projects }
    else if equal_text(path, registry) { RegisteredBytes::Registry }
    else { RegisteredBytes::Read }
}

fn default_report_path() -> (path: Option<String>)
    ensures path.is_some() && path.unwrap()@ == ".chrono-harness/state/bootstrap.json"@,
{
    Some(".chrono-harness/state/bootstrap.json".to_string())
}

pub fn ordinary_state_input(named_owner: bool, state_input: bool) -> (required: bool)
    ensures required == (!named_owner && state_input),
{
    !named_owner && state_input
}
}

#[cfg(not(verus_keep_ghost))]
use crate::files::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::{
    bindings::{Declarations, Environment, NativePlatform},
    environment::Prepared,
    execution::{Method, methods},
    verified_bindings as policy,
};
#[cfg(not(verus_keep_ghost))]
use crate::{codec::json, retention};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Installation {
    pub source: String,
    pub destination: String,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Participation {
    pub coordinator_root: String,
    pub program: String,
    pub git: String,
    pub config: String,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Entrypoint {
    pub tool: String,
    pub script: String,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct OwnerStage {
    pub source: String,
    pub selected: String,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Profile {
    pub schema: String,
    pub projects: String,
    pub rust_toolchain: String,
    pub tools: BTreeMap<String, String>,
    #[serde(default)]
    pub prerequisites: Vec<String>,
    pub operations: Vec<String>,
    pub install: Vec<Installation>,
    pub participation: Participation,
    pub entrypoint: Entrypoint,
    pub require_tool_bindings: bool,
    pub tool_bindings_registry: String,
    #[serde(default = "default_report_path")]
    pub report_path: Option<String>,
    pub rust_incremental: Option<bool>,
    pub host_environment: Option<BTreeMap<String, String>>,
    #[serde(default)]
    pub environment: BTreeMap<String, String>,
    pub owner_upgrade: Option<String>,
    pub owner_stage: Option<OwnerStage>,
    #[serde(default)]
    pub reuse_owner_operations: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4f6354e4b72c18ed33099a09fa9982e5b9a6409666eff331223c76434ee2ae38 Convert a host_path admission into the checked native path or diagnostic.
pub fn path(root: &Path, declared: &str, prefix: &[u8]) -> Result<PathBuf, String> {
    if !policy::host_path(declared.as_bytes(), prefix) {
        return Err(format!("invalid bootstrap path: {declared}"));
    }
    crate::files::checked_path(root, declared)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1d2cf840ce1610dae513fe70a546db42bbb6b08fa6fd9957a6112f6ebf518e35 Request the guarded native read_original operation without a named slot.
pub fn read(root: &Path, declared: &str, prefix: &[u8]) -> Result<Vec<u8>, String> {
    read_original(root, declared, prefix, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4bbf31f4d0ccbaa0bf0d6c049b818d9b828549adeb390f7d0806196a807c9029 Acquire the guarded_input lease and read the physical OS file while the lease is live.
pub(crate) fn read_original(
    root: &Path,
    declared: &str,
    prefix: &[u8],
    report_slot: Option<&str>,
) -> Result<Vec<u8>, String> {
    let needs_guard = guarded_input(report_slot.is_some(), prefix == b".chrono-harness/state/");
    let scope = needs_guard.then(|| retention::scope(root)).transpose()?;
    let _original = scope
        .as_ref()
        .map(|scope| scope.read(declared, report_slot))
        .transpose()?;
    let file = path(root, declared, prefix)?;
    let regular = file.is_file();
    let file = crate::files::physical(file, regular)
        .ok_or_else(|| format!("bootstrap input is not a regular file: {declared}"))?;
    fs::read(file).map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
impl Profile {
    /// 解析固定 producer 数据时不查询当前工作树，也不选择其可写环境。
    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        let profile: Self =
            serde_json::from_value(json(bytes)?).map_err(|error| error.to_string())?;
        if !policy::profile_options(
            &profile.schema,
            profile.require_tool_bindings,
            profile.owner_upgrade.is_some(),
            profile.owner_stage.is_some(),
            profile.reuse_owner_operations.is_empty(),
        ) {
            return Err("invalid bootstrap schema, bindings or owner mode".into());
        }
        let mut sequence = profile.prerequisites.clone();
        sequence.extend(profile.operations.iter().cloned());
        if !policy::valid_names(&sequence)
            || !policy::valid_names(&profile.reuse_owner_operations)
            || !policy::names_subset(&profile.reuse_owner_operations, &profile.operations)
        {
            return Err("invalid bootstrap operation sequence or owner reuse".into());
        }
        Ok(profile)
    }

    pub fn decode(root: &Path, bytes: &[u8]) -> Result<Self, String> {
        let profile = Self::parse(bytes)?;
        path(root, &profile.projects, b".chrono-harness/")?;
        path(
            root,
            &profile.tool_bindings_registry,
            b".chrono-harness/ci/",
        )?;
        path(root, &profile.entrypoint.script, b".chrono-harness/ci/")?;
        if profile.report_path.is_some()
            || profile.owner_upgrade.is_some()
            || profile.owner_stage.is_some()
        {
            profile.report_destination(root)?;
        }
        let participation = &profile.participation;
        if !policy::participation_mode(
            &participation.coordinator_root,
            Path::new(&participation.git).is_absolute(),
        ) {
            return Err("unsupported bootstrap participation declaration".into());
        }
        path(root, &participation.program, b".chrono-harness/bin/")?;
        path(root, &participation.config, b".chrono-harness/")?;
        if let Some(upgrade) = &profile.owner_upgrade {
            path(root, upgrade, b".chrono-harness/ci/")?;
        }
        if let Some(stage) = &profile.owner_stage {
            path(root, &stage.source, b"")?;
            path(root, &stage.selected, b".chrono-harness/bin/")?;
        }
        let destinations: Vec<_> = profile
            .install
            .iter()
            .map(|item| item.destination.clone())
            .collect();
        if !policy::valid_names(&destinations) {
            return Err("duplicate bootstrap installation destination".into());
        }
        for item in &profile.install {
            path(root, &item.source, b"")?;
            path(root, &item.destination, b".chrono-harness/bin/")?;
        }
        Ok(profile)
    }

    // verus-boundary 65218ccbeccfa4e5ce2d3da73206fe6bdea556048f29704d24711257c54c8463 Map an optional report declaration into the checked state directory path.
    pub fn report_destination(&self, root: &Path) -> Result<PathBuf, String> {
        path(
            root,
            self.report_path
                .as_deref()
                .ok_or("bootstrap consumer requires a current report path")?,
            b".chrono-harness/state/",
        )
    }

    /// 原生实现由完整 producer commit/tree 绑定；配置输入分别保留原摘要。
    // verus-boundary 295e06b7599db646785f422a4d2c3edfd30fc6298c1b52412071da286375466c Borrow the native profile strings in the verified inputs order.
    pub fn registration_paths<'a>(&'a self, config: &'a str) -> Vec<&'a str> {
        inputs(
            config,
            &self.projects,
            &self.entrypoint.script,
            &self.tool_bindings_registry,
            self.owner_upgrade.as_deref(),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
pub struct Loaded {
    pub profile: Profile,
    pub config: String,
    pub operations: BTreeMap<String, Method>,
    pub registrations: BTreeMap<String, String>,
    pub prepared: Prepared,
    pub declarations: Declarations,
}

#[cfg(not(verus_keep_ghost))]
impl Loaded {
    pub fn read(
        root: &Path,
        config: &str,
        native: &NativePlatform,
        environment: &Environment,
    ) -> Result<Self, String> {
        let bytes = read(root, config, b".chrono-harness/ci/")?;
        let profile = Profile::decode(root, &bytes)?;
        let prepared = Prepared::parse(root, &bytes, environment)?;
        let registry = read(
            root,
            &profile.tool_bindings_registry,
            b".chrono-harness/ci/",
        )?;
        let declarations = Declarations::parse(&bytes, native, Some(&registry))?
            .ok_or("native bootstrap requires tool bindings")?;
        let projects = read(root, &profile.projects, b".chrono-harness/")?;
        let mut registered = methods(&projects)?;
        let mut operations = BTreeMap::new();
        for (names, prerequisite) in [(&profile.prerequisites, true), (&profile.operations, false)]
        {
            for name in names {
                let mut rows = registered
                    .remove(name)
                    .ok_or_else(|| format!("unknown bootstrap operation: {name}"))?;
                if !policy::unique_method(rows.len()) {
                    return Err(format!("ambiguous bootstrap operation: {name}"));
                }
                let method = rows.pop().ok_or("missing registered method")?;
                if policy::needs_configured_tool(prerequisite, &method.tool)
                    && !profile.tools.contains_key(&method.tool)
                {
                    return Err(format!(
                        "bootstrap operation requires a configured tool: {name}: {}",
                        method.tool
                    ));
                }
                operations.insert(name.clone(), method);
            }
        }
        let mut registrations = BTreeMap::new();
        for declared in profile.registration_paths(config) {
            let raw = match registered_bytes(
                declared,
                config,
                &profile.projects,
                &profile.tool_bindings_registry,
            ) {
                RegisteredBytes::Config => &bytes,
                RegisteredBytes::Projects => &projects,
                RegisteredBytes::Registry => &registry,
                RegisteredBytes::Read => &read(root, declared, b".chrono-harness/ci/")?,
            };
            registrations.insert(declared.into(), sha256(raw));
        }
        Ok(Self {
            profile,
            config: config.into(),
            operations,
            registrations,
            prepared,
            declarations,
        })
    }
}
