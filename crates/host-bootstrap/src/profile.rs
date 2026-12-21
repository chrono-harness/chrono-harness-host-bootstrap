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

pub fn owner_paths<U,S,E,A:FnOnce(U)->Result<(),E>,B:FnOnce(S)->Result<(),E>>(
    upgrade:Option<U>, stage:Option<S>, check_upgrade:A, check_stage:B,
) -> (out:Result<(),E>)
    requires forall|u:U| check_upgrade.requires((u,)), forall|s:S| check_stage.requires((s,)),
    ensures (upgrade.is_some() && out.is_err() && check_upgrade.ensures((upgrade.unwrap(),),out))
        || ((upgrade.is_none() || check_upgrade.ensures((upgrade.unwrap(),),Ok::<(),E>(())))
            && match stage { Some(s) => check_stage.ensures((s,),out), None => out == Ok(()) }),
{
    if let Some(u) = upgrade { check_upgrade(u)?; }
    if let Some(s) = stage { return check_stage(s); }
    Ok(())
}

pub fn installation_paths<'a,E,F:Fn(&'a str,&'static str)->Result<(),E>>(
    source:&'a str, target:&'a str, check:F,
) -> (out:Result<(),E>)
    requires check.requires((source,"")), check.requires((target,".chrono-harness/bin/")),
    ensures (out.is_err() && check.ensures((source,""),out)) ||
        (check.ensures((source,""),Ok::<(),E>(())) && check.ensures((target,".chrono-harness/bin/"),out)),
{
    check(source,"")?;
    check(target,".chrono-harness/bin/")
}

pub fn registration_digest<F:FnOnce()->Result<Vec<u8>,String>,H:Fn(&Vec<u8>)->String>(
    declared:&str, config:(&str,&Vec<u8>), projects:(&str,&Vec<u8>), registry:(&str,&Vec<u8>),
    read:F, hash:H,
) -> (out:Result<String,String>)
    requires read.requires(()), forall|input:&Vec<u8>| hash.requires((input,)),
    ensures if declared@ == config.0@ { out.is_ok() && hash.ensures((config.1,),out->Ok_0) }
        else if declared@ == projects.0@ { out.is_ok() && hash.ensures((projects.1,),out->Ok_0) }
        else if declared@ == registry.0@ { out.is_ok() && hash.ensures((registry.1,),out->Ok_0) }
        else { match out {
            Err(e) => read.ensures((),Err::<Vec<u8>,String>(e)),
            Ok(digest) => exists|bytes:Vec<u8>| #[trigger] read.ensures((),Ok::<Vec<u8>,String>(bytes))
                && hash.ensures((&bytes,),digest),
        }},
{
    match registered_bytes(declared,config.0,projects.0,registry.0) {
        RegisteredBytes::Config => Ok(hash(config.1)),
        RegisteredBytes::Projects => Ok(hash(projects.1)),
        RegisteredBytes::Registry => Ok(hash(registry.1)),
        RegisteredBytes::Read => { let bytes = read()?; Ok(hash(&bytes)) }
    }
}

pub fn registration_step<'a>(prerequisites:&'a [String], operations:&'a [String], i:usize)
    -> (out:(&'a String,bool))
    requires i < prerequisites.len() + operations.len(),
    ensures out == if i < prerequisites.len() { (&prerequisites@[i as int],true) }
        else { (&operations@[i-prerequisites.len()],false) },
{
    if i < prerequisites.len() { (&prerequisites[i],true) }
    else { (&operations[i-prerequisites.len()],false) }
}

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
use crate::{
    bindings::{Declarations, Environment, NativePlatform},
    environment::Prepared,
    execution::{Method, methods},
    verified_bindings as policy,
};
#[cfg(not(verus_keep_ghost))]
use crate::{codec::json, retention};
#[cfg(not(verus_keep_ghost))]
use crate::{
    construction::{NativeSteps, execute_ordered},
    files::sha256,
};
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

    // verus-boundary 0da807bb964f90fbf3959e06857e330a479aac3bdc76c31f918e9c8b404ee869 Supply native path checks, owner mode and install rows to report_required, participation, owner_paths, installation_paths and execute_ordered.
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
        let check = |name: &str, prefix: &str| path(root, name, prefix.as_bytes()).map(|_| ());
        owner_paths(
            profile.owner_upgrade.as_deref(),
            profile.owner_stage.as_ref(),
            |upgrade| check(upgrade, ".chrono-harness/ci/"),
            |stage| installation_paths(&stage.source, &stage.selected, check),
        )?;
        let destinations: Vec<_> = profile
            .install
            .iter()
            .map(|item| item.destination.clone())
            .collect();
        unique_installations(&destinations)?;
        execute_ordered(
            profile.install.len(),
            &mut NativeSteps(|index: usize| {
                let item = &profile.install[index];
                installation_paths(&item.source, &item.destination, check)
            }),
        )?;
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
    // verus-boundary 9221f5725d0ad68dfc89fe62ed58558de16e2f47db395a5b2b5811ffd8022355 Load declarations and supply the registered method table and file digests to registration_step, method_for, tool_available and registration_digest.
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
        execute_ordered(
            profile.prerequisites.len() + profile.operations.len(),
            &mut NativeSteps(|index: usize| {
                let (name, prerequisite) =
                    registration_step(&profile.prerequisites, &profile.operations, index);
                let method = method_for(name, registered.remove(name))?;
                tool_available(name, prerequisite, &method.tool, || {
                    profile.tools.contains_key(&method.tool)
                })?;
                operations.insert(name.clone(), method);
                Ok::<_, String>(())
            }),
        )?;
        let mut registrations = BTreeMap::new();
        let inputs = profile.registration_paths(config);
        execute_ordered(
            inputs.len(),
            &mut NativeSteps(|index: usize| {
                let declared = inputs[index];
                let digest = registration_digest(
                    declared,
                    (config, &bytes),
                    (&profile.projects, &projects),
                    (&profile.tool_bindings_registry, &registry),
                    || read(root, declared, b".chrono-harness/ci/"),
                    |raw| sha256(raw),
                )?;
                registrations.insert(declared.into(), digest);
                Ok::<_, String>(())
            }),
        )?;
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
