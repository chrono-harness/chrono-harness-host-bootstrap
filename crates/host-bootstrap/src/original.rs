//! 原始构建报告的候选校验器；只读取 producer 声明和原字节，不启动其工具或选择可写环境。
#[cfg(verus_keep_ghost)]
use super::{
    Executable, SourceIdentity,
    artifact_identity::{digest_format, equal_text},
    bad_path_byte, host_path, host_variable, same_name_list, stream_matches, text_list_equal,
    unique_method, valid_sha256,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity::equal_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{
    SourceIdentity, host_path, host_variable, stream_matches, text_list_equal, unique_method,
    valid_sha256,
};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {
pub fn host_declaration(matches:bool) -> (out:Result<(),&'static str>)
    ensures out==if matches {Ok(())} else {Err("original producer host environment declaration differs")},
{
    if !matches {return Err("original producer host environment declaration differs");}
    Ok(())
}

pub fn host_entry<F:FnOnce()->Result<(),String>>(key:&str,check:F) -> (out:Result<(),String>)
    requires check.requires(()),
    ensures if key@=="HOME"@ || key@=="CARGO_HOME"@ || key@=="TMPDIR"@ {check.ensures((),out)}
        else {out.is_err() && out->Err_0@=="invalid original producer host variable: "@+key@},
{
    if host_variable(key) {return check();}
    let mut message="invalid original producer host variable: ".to_string();
    message.push_str(key);
    Err(message)
}

pub fn register_input<F:FnOnce()->bool>(path:&str,insert:F) -> (out:Result<(),String>)
    requires insert.requires(()),
    ensures match out {
        Ok(())=>insert.ensures((),true),
        Err(e)=>insert.ensures((),false) && e@=="duplicate original producer input: "@+path@,
    },
{
    if insert() {return Ok(());}
    let mut e="duplicate original producer input: ".to_string();
    e.push_str(path);
    Err(e)
}

pub fn tool_path<F:FnOnce()->Result<String,String>>(configured:&String,absolute:bool,slash:bool,join:F)
    -> (out:Result<String,String>)
    requires join.requires(()),
    ensures if !absolute && slash {join.ensures((),out)} else {out.is_ok() && out->Ok_0@==configured@},
{
    if !absolute && slash {join()} else {Ok(configured.clone())}
}

pub fn environment_entry(key:&str,actual:Option<&str>,expected:&str) -> (out:Result<(),String>)
    ensures if actual.is_some() && actual.unwrap()@==expected@ {out==Ok(())}
        else {out.is_err() && out->Err_0@=="original producer environment differs: "@+key@},
{
    if recorded_value(actual,expected) {return Ok(());}
    let mut e="original producer environment differs: ".to_string();
    e.push_str(key);
    Err(e)
}

pub fn execution_streams<S,E,F:FnOnce()->E,O:FnOnce(S)->Result<S,E>,R:FnOnce(S)->Result<(),E>>(
    valid:bool,error:F,state:S,stdout:O,stderr:R) -> (out:Result<(),E>)
    requires error.requires(()),stdout.requires((state,)),forall|s:S| stderr.requires((s,)),
    ensures if !valid {out.is_err() && error.ensures((),out->Err_0)}
        else {(out.is_err() && stdout.ensures((state,),Err::<S,E>(out->Err_0))) ||
            exists|s:S| #[trigger] stdout.ensures((state,),Ok::<S,E>(s)) && stderr.ensures((s,),out)},
{
    if !valid {return Err(error());}
    let next=stdout(state)?;
    stderr(next)
}

pub fn admit_original(header:bool,source_present:bool,clean:bool,immutable:bool,registrations:bool)
    -> (out:Result<(),&'static str>)
    ensures out==if !header {Err("original producer header differs")}
        else if !source_present {Err("original producer source is missing")}
        else if !clean || !immutable {Err("original producer clean source differs")}
        else if !registrations {Err("original producer registrations differ")}
        else {Ok(())},
{
    if !header {return Err("original producer header differs");}
    if !source_present {return Err("original producer source is missing");}
    if !clean || !immutable {return Err("original producer clean source differs");}
    if !registrations {return Err("original producer registrations differ");}
    Ok(())
}


pub fn fixed_source(same_host:bool,identity:Option<&SourceIdentity>) -> (out:Result<(&str,&str),&'static str>)
    ensures if !same_host {out==Err("fixed original producer belongs to another host")} else {
        match identity {
            None=>out==Err("fixed original producer source is missing"),
            Some(source)=>match (&source.commit,&source.tree) {
                (None,_)=>out==Err("fixed original producer commit is missing"),
                (_,None)=>out==Err("fixed original producer tree is missing"),
                (Some(commit),Some(tree))=>out.is_ok() && out->Ok_0.0@==commit@ && out->Ok_0.1@==tree@,
            },
        }
    },
{
    if !same_host {return Err("fixed original producer belongs to another host");}
    let Some(source)=identity else {return Err("fixed original producer source is missing");};
    let Some(commit)=&source.commit else {return Err("fixed original producer commit is missing");};
    let Some(tree)=&source.tree else {return Err("fixed original producer tree is missing");};
    Ok((commit.as_str(),tree.as_str()))
}

pub fn producer_method<T>(name:&str,rows:Option<Vec<T>>) -> (out:Result<T,String>)
    ensures match rows {
        None=>out.is_err() && out->Err_0@=="unknown original producer operation: "@+name@,
        Some(v)=>if v.len()==1 {out==Ok(v@[0])}
            else {out.is_err() && out->Err_0@=="ambiguous original producer operation: "@+name@},
    },
{
    let mut message=match rows {
        None=>"unknown original producer operation: ".to_string(),
        Some(mut methods)=>{
            if unique_method(methods.len()) {return Ok(methods.pop().unwrap());}
            "ambiguous original producer operation: ".to_string()
        }
    };
    message.push_str(name);
    Err(message)
}

pub fn producer_bindings(count:usize, paths_absolute:(bool,bool), cargo:&[u8],rustc:&[u8])
    -> (out:Result<(),&'static str>)
    ensures out==if count!=2 {Err("original producer executable bindings differ")}
        else if !paths_absolute.0 || !digest_format(cargo@) {Err("original producer cargo binding differs")}
        else if !paths_absolute.1 || !digest_format(rustc@) {Err("original producer rustc binding differs")}
        else {Ok(())},
{
    if count!=2 {return Err("original producer executable bindings differ");}
    if !paths_absolute.0 || !valid_sha256(cargo) {return Err("original producer cargo binding differs");}
    if !paths_absolute.1 || !valid_sha256(rustc) {return Err("original producer rustc binding differs");}
    Ok(())
}

pub fn producer_executable<F:FnOnce()->Result<String,String>>(binding:Option<&Executable>,recorded:&str,configured:F)
    -> (out:Result<String,String>)
    requires configured.requires(()),
    ensures match binding {
        Some(exe)=>if exe.sha256@==recorded@ {out.is_ok() && out->Ok_0@==exe.path@}
            else {out.is_err() && out->Err_0@=="original producer operation executable differs"@},
        None=>configured.ensures((),out),
    },
{
    match binding {
        None=>configured(),
        Some(exe)=>if equal_text(recorded,exe.sha256.as_str()) { Ok(exe.path.clone()) }
            else {Err("original producer operation executable differs".to_string())},
    }
}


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
// verus-boundary 28b58759513deb81b3735ca6720ca0955952cdb26a06606c796b92993ef08bf5 Decode the host report and pass its native path comparison to fixed_source before reading committed bytes.
pub fn validate_fixed_execution(
    root: &Path,
    environment: &crate::bindings::Environment,
    native: &NativePlatform,
    raw: &[u8],
) -> Result<Report, String> {
    let report: Report = crate::codec::decode(raw)?;
    let (commit, tree) =
        fixed_source(Path::new(&report.host_root) == root, report.source.as_ref())?;
    let fixed = crate::source::Committed::new(root, environment, commit, tree)?;
    let producer = Producer::read(&report.config, native, &|path| fixed.read(path))?;
    producer.validate(raw, &fixed.observation(), &|path| {
        crate::profile::read(root, path, b".chrono-harness/state/")
    })
}

#[cfg(not(verus_keep_ghost))]
pub struct Producer {
    pub profile: Profile,
    config: String,
    registrations: BTreeMap<String, String>,
    methods: BTreeMap<String, Method>,
}

#[cfg(not(verus_keep_ghost))]
impl Producer {
    // verus-boundary 427a2f8e76838f2b455ded4460f2bd2497421d847b75c6dcb016331b83b66cfa Bind native registry and method lookups, data and digests to producer_method, registered_bytes and register_input.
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
        Declarations::parse(&raw, native, Some(&registry))?
            .ok_or("original producer requires executable bindings")?;
        let projects = input(&profile.projects)?;
        let mut registered = methods(&projects)?;
        let mut selected = BTreeMap::new();
        for name in profile.prerequisites.iter().chain(&profile.operations) {
            selected.insert(
                name.clone(),
                producer_method(name, registered.remove(name))?,
            );
        }
        let paths = profile.registration_paths(config);
        let mut registrations = BTreeMap::new();
        for path in paths {
            declared(path, b".chrono-harness/")?;
            use crate::profile::{RegisteredBytes, registered_bytes};
            let hash = match registered_bytes(
                path,
                config,
                &profile.projects,
                &profile.tool_bindings_registry,
            ) {
                RegisteredBytes::Config => sha256(&raw),
                RegisteredBytes::Projects => sha256(&projects),
                RegisteredBytes::Registry => sha256(&registry),
                RegisteredBytes::Read => sha256(&input(path)?),
            };
            register_input(path, || {
                registrations.insert(path.to_owned(), hash).is_none()
            })?;
        }
        Ok(Self {
            profile,
            config: config.into(),
            registrations,
            methods: selected,
        })
    }

    /// 核原始源码、执行、SDK 选择与两流。安装集、owner stage 和发布事务由各自调用方另核。
    // verus-boundary c881a54e2f1f673bbbc526c67c96c2994346314aaa1925cf8ca04ce439b89c0a Decode SDK and operation records and observe native paths for verified registration, host environment, executable and ordered stream checks.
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
        let header = policy::original_header(
            &report.schema,
            matches!(report.status, BuildStatus::Passed),
            &report.config,
            &self.config,
            root.is_absolute(),
            imported,
            report.error.is_some(),
        );
        admit_original(
            header,
            report.source.is_some(),
            report
                .source
                .as_ref()
                .is_some_and(|source| policy::original_source(source, observed)),
            policy::immutable_producer(
                observed.commit.as_deref().unwrap_or("").as_bytes(),
                observed.tree.as_deref().unwrap_or("").as_bytes(),
            ),
            report.registrations == self.registrations,
        )?;
        let executables: Vec<Executable> = serde_json::from_value(
            report
                .executables
                .clone()
                .ok_or("original producer executable bindings are missing")?,
        )
        .map_err(|error| error.to_string())?;
        let binding = |index: usize| {
            executables.get(index).map_or((false, &[][..]), |exe| {
                (Path::new(&exe.path).is_absolute(), exe.sha256.as_bytes())
            })
        };
        let (cargo, cargo_hash) = binding(0);
        let (rustc, rustc_hash) = binding(1);
        producer_bindings(executables.len(), (cargo, rustc), cargo_hash, rustc_hash)?;
        let mut selected = BTreeMap::new();
        let mut versions = BTreeMap::new();
        for (name, actual) in ["cargo", "rustc"].into_iter().zip(&executables) {
            selected.insert(name, actual);
            versions.insert(name.to_owned(), actual.version.clone());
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
            environment_entry(
                key,
                report.environment.get(key).and_then(|v| v.as_deref()),
                expected,
            )
        };
        for (key, value) in [
            ("RUSTUP_TOOLCHAIN", self.profile.rust_toolchain.as_str()),
            ("RUSTC", &selected["rustc"].path),
            ("RUSTC_WRAPPER", ""),
            ("RUSTC_WORKSPACE_WRAPPER", ""),
        ] {
            environment(key, value)?;
        }
        if let Some(value) = crate::environment::incremental_value(self.profile.rust_incremental) {
            environment("CARGO_INCREMENTAL", value)?;
        }
        host_declaration(report.host_environment == self.profile.host_environment)?;
        if let Some(values) = &self.profile.host_environment {
            for (key, value) in values {
                host_entry(key, || {
                    declared(value, b".chrono-harness/cache/")?;
                    environment(
                        key,
                        root.join(value).to_str().ok_or("non UTF-8 producer home")?,
                    )
                })?;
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
            let executable = producer_executable(
                selected.get(method.tool.as_str()).copied(),
                &row.executable_sha256,
                || {
                    let configured = self.profile.tools.get(&method.tool).ok_or_else(|| {
                        format!("missing original producer tool: {}", method.tool)
                    })?;
                    tool_path(
                        configured,
                        Path::new(configured).is_absolute(),
                        configured.contains('/'),
                        || {
                            Ok(root
                                .join(configured)
                                .to_str()
                                .ok_or("non UTF-8 producer tool")?
                                .into())
                        },
                    )
                },
            )?;
            let argv = operation_argv(executable, method, Path::new(&row.stdout.path))?;
            let valid = policy::operation_record_matches(
                &row.tool,
                &method.tool,
                &row.argv,
                &argv,
                &row.cwd,
                &report.host_root,
                row.pid,
                row.exit_code,
            );
            let mut verify = |index: usize| {
                let descriptor = [&row.stdout, &row.stderr][index];
                original_stream(
                    &descriptor.path,
                    &descriptor.sha256,
                    descriptor.size,
                    |path| paths.insert(path),
                    |path| {
                        let bytes = stream(path)?;
                        Ok((sha256(&bytes), bytes.len() as u64))
                    },
                )
            };
            execution_streams(
                valid,
                || {
                    format!(
                        "original producer operation execution differs: {}",
                        row.operation
                    )
                },
                &mut verify,
                |verify| {
                    verify(0)?;
                    Ok(verify)
                },
                |verify| verify(1),
            )?;
        }
        Ok(report)
    }
}
