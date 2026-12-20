//! 当前宿主启动配置与构建操作的预检；读取显式输入，通过登记判官解析方法，尚未运行构建操作。
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{self as policy, artifact_identity::equal_text};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity::equal_text;

verus! {

pub fn configuration(schema:&str, bound:bool, upgrade:bool, stage:bool, sequence:&Vec<String>,
    reuse:&Vec<String>, operations:&Vec<String>) -> (result:Result<(),&'static str>)
    ensures if schema@ != "chrono-bootstrap/v1"@ || !bound || (upgrade && stage) || (reuse.len()>0 && !upgrade) {
        result.is_err() && result->Err_0@ == "invalid bootstrap schema, bindings or owner mode"@
    } else {
        &&& result.is_ok() == (policy::unique_names(sequence@) && policy::unique_names(reuse@)
            && forall|i:int| 0<=i<reuse.len() ==> policy::name_member(operations@,(#[trigger] reuse@[i])@))
        &&& result.is_err() ==> result->Err_0@ == "invalid bootstrap operation sequence or owner reuse"@
    },
{
    if !policy::profile_options(schema,bound,upgrade,stage,reuse.len()==0) {
        return Err("invalid bootstrap schema, bindings or owner mode");
    }
    if !policy::valid_names(sequence) || !policy::valid_names(reuse) || !policy::names_subset(reuse,operations) {
        return Err("invalid bootstrap operation sequence or owner reuse");
    }
    Ok(())
}

pub fn report_required<E,F:FnOnce()->Result<(),E>>(declared:bool,upgrade:bool,stage:bool,validate:F)
    -> (out:Result<(),E>)
    requires validate.requires(()),
    ensures if declared || upgrade || stage { validate.ensures((),out) } else { out == Ok(()) },
{ if declared || upgrade || stage { validate() } else { Ok(()) } }

pub fn participation(coordinator:&str,absolute:bool) -> (out:Result<(),&'static str>)
    ensures out.is_ok() == (coordinator@ == "git-main-worktree"@ && absolute),
        out.is_err() ==> out->Err_0@ == "unsupported bootstrap participation declaration"@,
{
    if policy::participation_mode(coordinator,absolute) { Ok(()) }
    else { Err("unsupported bootstrap participation declaration") }
}

pub fn unique_installations(destinations:&Vec<String>) -> (out:Result<(),&'static str>)
    ensures out.is_ok() == policy::unique_names(destinations@),
        out.is_err() ==> out->Err_0@ == "duplicate bootstrap installation destination"@,
{
    if policy::valid_names(destinations) { Ok(()) }
    else { Err("duplicate bootstrap installation destination") }
}

pub fn method_for<T>(name:&str, rows:Option<Vec<T>>) -> (out:Result<T,String>)
    ensures match rows {
        None => out.is_err() && out->Err_0@ == "unknown bootstrap operation: "@ + name@,
        Some(v) => if v.len()==1 { out == Ok(v@[0]) }
            else { out.is_err() && out->Err_0@ == "ambiguous bootstrap operation: "@ + name@ },
    },
{
    let mut message=match rows {
        None => "unknown bootstrap operation: ".to_string(),
        Some(mut methods) => {
            if policy::unique_method(methods.len()) {
                return Ok(methods.pop().unwrap());
            }
            "ambiguous bootstrap operation: ".to_string()
        }
    };
    message.push_str(name);
    Err(message)
}

pub fn tool_available<F:FnOnce()->bool>(name:&str,prerequisite:bool,tool:&str,configured:F)
    -> (out:Result<(),String>)
    requires configured.requires(()),
    ensures if !prerequisite && (tool@ == "cargo"@ || tool@ == "rustc"@) { out == Ok(()) }
        else { configured.ensures((),out.is_ok()) && (out.is_err() ==>
            out->Err_0@ == "bootstrap operation requires a configured tool: "@ + name@ + ": "@ + tool@) },
{
    if policy::needs_configured_tool(prerequisite,tool) && !configured() {
        let mut msg="bootstrap operation requires a configured tool: ".to_string();
        msg.push_str(name);
        msg.push_str(": ");
        msg.push_str(tool);
        return Err(msg);
    }
    Ok(())
}


pub fn declared_path<P,F:FnOnce()->Result<P,String>,D:FnOnce()->String>(
    bytes:&[u8], prefix:&[u8], resolve:F, invalid:D,
) -> (result:Result<P,String>)
    requires resolve.requires(()), invalid.requires(()),
    ensures if bytes.len() > 0 && prefix.len() <= bytes.len()
        && (forall|i:int| 0 <= i < prefix.len() ==> bytes[i] == prefix[i])
        && (forall|i:int| 0 <= i < bytes.len() ==> !policy::bad_path_byte(bytes@, i)) {
        resolve.ensures((),result)
    } else { result.is_err() && invalid.ensures((),result->Err_0) },
{
    if !policy::host_path(bytes,prefix) { return Err(invalid()); }
    resolve()
}

pub fn report_file<'a,P,F:FnOnce(&'a str)->Result<P,String>>(declared:Option<&'a str>, resolve:F)
    -> (out:Result<P,String>)
    requires forall|s:&'a str| resolve.requires((s,)),
    ensures match declared {
        Some(path) => resolve.ensures((path,),out),
        None => out.is_err() && out->Err_0@ == "bootstrap consumer requires a current report path"@,
    },
{
    let Some(path) = declared else {
        return Err("bootstrap consumer requires a current report path".to_string());
    };
    resolve(path)
}

/// Retain the scope alongside the read lease through the physical read.
pub fn input_lease<S,L,E,A:FnOnce()->Result<S,E>,R:FnOnce(&S)->Result<L,E>>(
    named:bool, state:bool, acquire:A, retain:R,
) -> (out:Result<Option<(L,S)>,E>)
    requires acquire.requires(()), forall|s:&S| retain.requires((s,)),
    ensures if named || state {
        match out {
            Ok(Some((lease,scope))) => acquire.ensures((),Ok::<S,E>(scope))
                && retain.ensures((&scope,),Ok::<L,E>(lease)),
            Err(e) => acquire.ensures((),Err::<S,E>(e))
                || exists|s:S| #[trigger] acquire.ensures((),Ok::<S,E>(s))
                    && retain.ensures((&s,),Err::<L,E>(e)),
            _ => false,
        }
    } else { out == Ok(None) },
{
    if !guarded_input(named,state) { return Ok(None); }
    let scope = acquire()?;
    let lease = retain(&scope)?;
    Ok(Some((lease,scope)))
}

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
// verus-boundary 937c5e3bebffb8940c54a7be44fed48ff0c7bdbd38972cafbc3849c319dd9f9e Supply checked_path and render the original declaration for declared_path.
pub fn path(root: &Path, declared: &str, prefix: &[u8]) -> Result<PathBuf, String> {
    declared_path(
        declared.as_bytes(),
        prefix,
        || crate::files::checked_path(root, declared),
        || format!("invalid bootstrap path: {declared}"),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1d2cf840ce1610dae513fe70a546db42bbb6b08fa6fd9957a6112f6ebf518e35 Request the guarded native read_original operation without a named slot.
pub fn read(root: &Path, declared: &str, prefix: &[u8]) -> Result<Vec<u8>, String> {
    read_original(root, declared, prefix, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cf5acc486e5a44e94b5386cec0a4fd19eebd32c74f7a0881230f7b48bfb0874b Use input_lease to retain the native scope while reading the physical OS file.
pub(crate) fn read_original(
    root: &Path,
    declared: &str,
    prefix: &[u8],
    report_slot: Option<&str>,
) -> Result<Vec<u8>, String> {
    let _original = input_lease(
        report_slot.is_some(),
        prefix == b".chrono-harness/state/",
        || retention::scope(root),
        |scope| scope.read(declared, report_slot),
    )?;
    let file = path(root, declared, prefix)?;
    let regular = file.is_file();
    let file = crate::files::physical(file, regular)
        .ok_or_else(|| format!("bootstrap input is not a regular file: {declared}"))?;
    fs::read(file).map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
impl Profile {
    /// 解析固定 producer 数据时不查询当前工作树，也不选择其可写环境。
    // verus-boundary 78e8e14d7f70a976523b258a69142ca04064c9462eeab8959ed319d8dc1e7799 Decode the JSON profile and pass the ordered prerequisite and operation names to configuration.
    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        let profile: Self =
            serde_json::from_value(json(bytes)?).map_err(|error| error.to_string())?;
        let mut sequence = profile.prerequisites.clone();
        sequence.extend(profile.operations.iter().cloned());
        configuration(
            &profile.schema,
            profile.require_tool_bindings,
            profile.owner_upgrade.is_some(),
            profile.owner_stage.is_some(),
            &sequence,
            &profile.reuse_owner_operations,
            &profile.operations,
        )?;
        Ok(profile)
    }

    // verus-boundary cda87dd52e9618010e0b30a1e90b973b19072c24550f4fe1978bbbd9d193298d Supply native profile path checks and destination lists to report_required, participation and unique_installations.
    pub fn decode(root: &Path, bytes: &[u8]) -> Result<Self, String> {
        let profile = Self::parse(bytes)?;
        path(root, &profile.projects, b".chrono-harness/")?;
        path(
            root,
            &profile.tool_bindings_registry,
            b".chrono-harness/ci/",
        )?;
        path(root, &profile.entrypoint.script, b".chrono-harness/ci/")?;
        report_required(
            profile.report_path.is_some(),
            profile.owner_upgrade.is_some(),
            profile.owner_stage.is_some(),
            || profile.report_destination(root).map(|_| ()),
        )?;
        let participant = &profile.participation;
        participation(
            &participant.coordinator_root,
            Path::new(&participant.git).is_absolute(),
        )?;
        path(root, &participant.program, b".chrono-harness/bin/")?;
        path(root, &participant.config, b".chrono-harness/")?;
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
        unique_installations(&destinations)?;
        for item in &profile.install {
            path(root, &item.source, b"")?;
            path(root, &item.destination, b".chrono-harness/bin/")?;
        }
        Ok(profile)
    }

    // verus-boundary e1f68c8746a6015528329235c322c5cb90797828d2bc1470e8d4061d11f91f8c Borrow the optional declaration and supply a state path resolver to report_file.
    pub fn report_destination(&self, root: &Path) -> Result<PathBuf, String> {
        report_file(self.report_path.as_deref(), |declared| {
            path(root, declared, b".chrono-harness/state/")
        })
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
    // verus-boundary e8eb067356595e21c57239dd8e78e6f5fe34f8c221ec7ec8fc21ed3c15268008 Load the declared files, resolve registered rows through method_for and tool_available and hash registered_bytes.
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
                let method = method_for(name, registered.remove(name))?;
                tool_available(name, prerequisite, &method.tool, || {
                    profile.tools.contains_key(&method.tool)
                })?;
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
