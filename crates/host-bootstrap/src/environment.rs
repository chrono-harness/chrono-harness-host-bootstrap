//! 显式环境选择与 Rustup 调用；不修改进程全局环境或全局默认工具链。
#[cfg(verus_keep_ghost)]
use super::{ProbeAction, construction::BuildFailure, probe_action, process_exit};
#[cfg(verus_keep_ghost)]
use super::{environment_key, environment_value, host_variable, valid_environment_key};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{environment_key, environment_value, host_variable};
#[cfg(not(verus_keep_ghost))]
use crate::{
    construction::BuildFailure,
    verified_bindings::{ProbeAction, probe_action, process_exit},
};
use vstd::prelude::*;

verus! {

pub fn assignment(key:&[u8],value:&[u8]) -> (out:Result<(),&'static str>)
    ensures out.is_ok() == (valid_environment_key(key@) &&
        forall|i:int| 0<=i<value.len() ==> value@[i]!=0),
        out.is_err() ==> out->Err_0@ == "invalid bootstrap environment selection"@,
{
    if explicit_binding(key,value) { Ok(()) } else { Err("invalid bootstrap environment selection") }
}

pub fn assign_explicit<F:FnOnce()>(key:&[u8],value:&[u8],insert:F) -> (out:Result<(),&'static str>)
    requires insert.requires(()),
    ensures out.is_ok() == (valid_environment_key(key@) &&
            forall|i:int| 0<=i<value.len() ==> value[i]!=0),
        out.is_ok() ==> insert.ensures((),()),
        out.is_err() ==> out->Err_0@ == "invalid bootstrap environment selection"@,
{
    assignment(key,value)?;
    insert();
    Ok(())
}

pub fn sdk_environment<'a,S,F:Fn(S,&'static str,&'a str)->S>(
    state:S, toolchain:&'a str, incremental:Option<bool>, set:F,
) -> (out:S)
    requires forall|s:S,k:&'static str,v:&'a str| set.requires((s,k,v)),
    ensures exists|first:S,second:S| #[trigger] set.ensures((state,"RUSTUP_TOOLCHAIN",toolchain),first)
        && #[trigger] set.ensures((first,"CARGO_TERM_COLOR","never"),second)
        && match incremental {
            None => out == second,
            Some(value) => set.ensures((second,"CARGO_INCREMENTAL",if value {"1"} else {"0"}),out),
        },
{
    let first = set(state,"RUSTUP_TOOLCHAIN",toolchain);
    let second = set(first,"CARGO_TERM_COLOR","never");
    match incremental_value(incremental) {
        Some(v) => set(second,"CARGO_INCREMENTAL",v),
        None => second,
    }
}

pub fn sdk_versions<B,T,E,C:FnOnce()->Result<B,E>,R:FnOnce()->Result<T,E>>(
    cargo:C, rustc:R,
) -> (out:Result<(B,T),E>)
    requires cargo.requires(()), rustc.requires(()),
    ensures match out {
        Ok((c,r)) => cargo.ensures((),Ok::<B,E>(c)) && rustc.ensures((),Ok::<T,E>(r)),
        Err(e) => cargo.ensures((),Err::<B,E>(e)) ||
            ((exists|c:B| #[trigger] cargo.ensures((),Ok::<B,E>(c))) && rustc.ensures((),Err::<T,E>(e))),
    },
{
    let c = cargo()?;
    Ok((c,rustc()?))
}

pub fn incremental_value(enable:Option<bool>) -> (out:Option<&'static str>)
    ensures out == match enable { None=>None,Some(true)=>Some("1"),Some(false)=>Some("0") },
{
    match enable { None=>None,Some(true)=>Some("1"),Some(false)=>Some("0") }
}

pub fn version_text<E,F:FnOnce()->Result<String,E>>(selected:Option<&str>,probe:F) -> (out:Result<String,E>)
    requires probe.requires(()),
    ensures match selected {
        Some(version)=>out.is_ok() && out->Ok_0@ == version@,
        None=>probe.ensures((),out),
    },
{
    match selected { Some(version)=>Ok(version.to_string()),None=>probe() }
}

pub fn compiler_environment<'a>(compiler:Option<&'a str>) -> (out:Option<[(&'static str,&'a str);3]>)
    ensures out.is_some() == compiler.is_some(),
        out.is_some() ==> out.unwrap()@[0] == ("RUSTC",compiler.unwrap())
            && out.unwrap()@[1] == ("RUSTC_WRAPPER","")
            && out.unwrap()@[2] == ("RUSTC_WORKSPACE_WRAPPER",""),
{
    match compiler {
        Some(path)=>Some([("RUSTC",path),("RUSTC_WRAPPER",""),("RUSTC_WORKSPACE_WRAPPER","")]),
        None=>None,
    }
}

pub fn activate_after_parse<D,T,V,S,P,A>(declarations:Result<D,String>,parse:P,activate:A)
    -> (out:Result<V,SetupError<S>>)
    where P:FnOnce()->Result<T,String>, A:FnOnce(T,D)->Result<V,SetupError<S>>,
    requires parse.requires(()), forall|t:T,d:D| activate.requires((t,d)),
    ensures match declarations {
        Err(e)=>out==Err(SetupError::Selection(e)),
        Ok(d)=>(exists|e:String| #[trigger] parse.ensures((),Err::<T,String>(e)) &&
                out==Err(SetupError::Selection(e))) ||
            (exists|t:T| #[trigger] parse.ensures((),Ok::<T,String>(t)) && activate.ensures((t,d),out)),
    },
{
    let bindings=declarations?;
    let prepared=parse()?;
    activate(prepared,bindings)
}


#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum SetupError<S> {
    Selection(String),
    Installer(S),
}

#[cfg(verus_keep_ghost)]
impl<S> vstd::std_specs::convert::FromSpecImpl<String> for SetupError<S> {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(message: String) -> Self { Self::Selection(message) }
}

impl<S> From<String> for SetupError<S> {
    fn from(message: String) -> (out: Self)
        ensures out == Self::Selection(message),
    { Self::Selection(message) }
}

pub fn installed<S>(success: bool, status: S) -> (out: Result<(),SetupError<S>>)
    ensures out == if success { Ok(()) } else { Err(SetupError::Installer(status)) },
{
    if success { Ok(()) } else { Err(SetupError::Installer(status)) }
}

pub fn prepare_sdk<E, I, F, A>(cargo: Result<bool,E>, install: I, format: F, add: A) -> (out: Result<(),E>)
    where I: FnOnce() -> Result<(),E>, F: FnOnce() -> Result<bool,E>, A: FnOnce() -> Result<(),E>,
    requires install.requires(()), format.requires(()), add.requires(()),
    ensures match cargo {
        Err(e) => out == Err(e),
        Ok(ready) => (!ready && out.is_err() && install.ensures((),out))
            || ((ready || install.ensures((),Ok::<(),E>(()))) && (
                (out.is_err() && format.ensures((),Err::<bool,E>(out->Err_0)))
                || (format.ensures((),Ok::<bool,E>(true)) && out == Ok(()))
                || (format.ensures((),Ok::<bool,E>(false)) && add.ensures((),out))
            )),
    },
{
    if let ProbeAction::InstallMinimal = probe_action(cargo?, true) { install()?; }
    if let ProbeAction::AddFormat = probe_action(format()?, false) { add()?; }
    Ok(())
}

pub fn from_setup<S,F>(failure: SetupError<S>, status: F) -> (out: BuildFailure)
    where F: FnOnce(S) -> (String,Option<i32>,Option<i32>),
    requires forall|s:S| status.requires((s,)),
    ensures match failure {
        SetupError::Selection(msg) => out.message == msg && out.exit_code.is_none(),
        SetupError::Installer(s) => exists|obs:(String,Option<i32>,Option<i32>)|
            #[trigger] status.ensures((s,),obs) && obs.0 == out.message && match obs.1 {
                Some(c) => out.exit_code == Some(c),
                None => if obs.2.is_some() && obs.2.unwrap() > 0 {
                    out.exit_code.is_some() && out.exit_code.unwrap() == -obs.2.unwrap()
                } else { out.exit_code.is_none() },
            },
    },
{
    match failure {
        SetupError::Selection(message) => BuildFailure {message,exit_code:None},
        SetupError::Installer(result) => {
            let (message,code,signal) = status(result);
            BuildFailure {message,exit_code:process_exit(code,signal)}
        }
    }
}


pub fn explicit_binding(key: &[u8], value: &[u8]) -> (valid: bool)
    ensures valid == (valid_environment_key(key@)
        && forall|i: int| 0 <= i < value.len() ==> value[i] != 0),
{
    environment_key(key) && environment_value(value)
}

// The erased index identifies the first failure in the proof.
pub enum HostSelectionError<E> { Empty, Key(Ghost<int>), Path(Ghost<int>, E) }

pub open spec fn allowed(row: (String, String, bool)) -> bool {
    !row.2 && (row.0@ == "HOME"@ || row.0@ == "CARGO_HOME"@ || row.0@ == "TMPDIR"@)
}

#[verifier::prophetic]
pub open spec fn resolved<P, E, F>(entry: (String, String, bool), path: P, resolve: F) -> bool
    where F: Fn(&String) -> Result<P, E>,
{
    allowed(entry) && resolve.ensures((&entry.1,), Ok::<P, E>(path))
}

#[verifier::prophetic]
pub open spec fn could_resolve<P, E, F>(entry: (String, String, bool), resolve: F) -> bool
    where F: Fn(&String) -> Result<P, E>,
{
    exists|path: P| #[trigger] resolved(entry, path, resolve)
}

#[verifier::prophetic]
pub open spec fn prior<P, E, F>(rows: &[(String, String, bool)], i: int, resolve: F) -> bool
    where F: Fn(&String) -> Result<P, E>,
{
    0 <= i < rows.len()
        && forall|j: int| 0 <= j < i ==> #[trigger] could_resolve(rows[j], resolve)
}

#[verifier::prophetic]
pub open spec fn host_outcome<P, E, F>(rows: &[(String, String, bool)], resolve: F, out: Result<Vec<P>, HostSelectionError<E>>) -> bool
    where F: Fn(&String) -> Result<P, E>,
{
    match out {
        Ok(paths) => rows.len() > 0 && paths.len() == rows.len()
                && forall|i: int| 0 <= i < rows.len() ==> resolved(rows[i], paths[i], resolve),
        Err(HostSelectionError::Empty) => rows.len() == 0,
        Err(HostSelectionError::Key(i)) => prior(rows, i@, resolve) && !allowed(rows[i@]),
        Err(HostSelectionError::Path(i, e)) => prior(rows, i@, resolve) && allowed(rows[i@])
                && resolve.ensures((&rows[i@].1,), Err::<P, E>(e)),
    }
}

/// Return paths in the same order as these entries once every admission and path check succeeds.
fn selected_paths<P, E, F>(rows: &[(String, String, bool)], resolve: F)
    -> (out: Result<Vec<P>, HostSelectionError<E>>)
    where F: Fn(&String) -> Result<P, E>,
    requires forall|value: &String| resolve.requires((value,)),
    ensures host_outcome(rows, resolve, out),
{
    let mut paths = Vec::new();
    if rows.len() == 0 { return Err(HostSelectionError::Empty); }
    let mut i = 0usize;
    while i < rows.len()
        invariant
            i <= rows.len(), rows.len() > 0, paths.len() == i,
            forall|value: &String| resolve.requires((value,)),
            forall|j: int| 0 <= j < i ==> resolved(rows[j], paths[j], resolve),
            forall|j: int| 0 <= j < i ==> #[trigger] could_resolve(rows[j], resolve),
        decreases rows.len() - i,
    {
        let row = &rows[i];
        assert(prior(rows, i as int, resolve));
        if !host_variable(&row.0) || row.2 {
            return Err(HostSelectionError::Key(Ghost(i as int)));
        }
        assert(allowed(rows[i as int]));
        match resolve(&row.1) {
            Err(e) => {
                return Err(HostSelectionError::Path(Ghost(i as int), e));
            },
            Ok(path) => {
                assert(resolved(*row, path, resolve));
                assert(could_resolve(*row, resolve));
                paths.push(path);
            },
        }
        i += 1;
    }
    Ok(paths)
}

pub fn host_paths<P, E, F>(entries: Option<&[(String, String, bool)]>, resolve: F)
    -> (out: Result<Vec<P>, HostSelectionError<E>>)
    where F: Fn(&String) -> Result<P, E>,
    requires forall|value: &String| resolve.requires((value,)),
    ensures match entries {
        None => match out { Ok(paths) => paths.len() == 0, _ => false },
        Some(rows) => host_outcome(rows, resolve, out),
    },
{
    match entries { None => Ok(Vec::new()), Some(rows) => selected_paths(rows, resolve) }
}

}

#[cfg(not(verus_keep_ghost))]
use crate::codec::{json, typed};
#[cfg(not(verus_keep_ghost))]
use crate::files::resolve_program;
#[cfg(not(verus_keep_ghost))]
use crate::profile::path as host_path;
#[cfg(not(verus_keep_ghost))]
use crate::{
    bindings::{self, Declarations, Environment, NativePlatform, Tools},
    verified_bindings::Executable,
};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    ffi::OsStr,
    path::{Path, PathBuf},
    process::ExitStatus,
};

#[cfg(not(verus_keep_ghost))]
pub type Failure = SetupError<ExitStatus>;
#[cfg(not(verus_keep_ghost))]
impl From<&str> for Failure {
    // verus-boundary 226fecd2483509421f94e6121fda0fd487d72ba8304b8b3be208b188d5f07621 Convert borrowed text to String for the verified SetupError selection conversion.
    fn from(message: &str) -> Self {
        Self::from(message.to_owned())
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for Failure {
    // verus-boundary 60b39f40cd310f0a3515b928b9cef4eb69434604ab620a470dc37af8d53f76ff Write selection text or the OS ExitStatus into the Rust formatter.
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Selection(message) => out.write_str(message),
            Self::Installer(status) => write!(out, "Rustup failed: {status}"),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub struct Prepared {
    pub environment: Environment,
    pub host_directories: Vec<PathBuf>,
    toolchain: String,
    incremental: Option<bool>,
}

#[derive(Debug)]
#[cfg(not(verus_keep_ghost))]
pub struct Selected {
    pub environment: Environment,
    pub versions: Tools<String>,
    pub bindings: Option<Tools<Executable>>,
}

#[cfg(not(verus_keep_ghost))]
impl Prepared {
    /// 只解析与观察声明的构建环境；不创建目录或启动进程。
    // verus-boundary 0e59cba2efb7d8c8cbbd1f1d7485d9cf9f236a08d3dea74a42cdc25891173405 Decode JSON and supply native environment insertions to assign_explicit and the ordered host_paths results.
    pub fn parse(root: &Path, bytes: &[u8], inherited: &Environment) -> Result<Self, String> {
        let config = json(bytes)?;
        let toolchain: String = typed(&config["rust_toolchain"])?;
        let incremental = config
            .get("rust_incremental")
            .map(typed::<bool>)
            .transpose()?;
        let mut environment = inherited.clone();
        let explicit = config
            .get("environment")
            .map(typed::<BTreeMap<String, String>>)
            .transpose()?
            .unwrap_or_default();
        for (key, value) in &explicit {
            assign_explicit(key.as_bytes(), value.as_bytes(), || {
                environment.insert(key.into(), value.into());
            })?;
        }
        let host = config
            .get("host_environment")
            .map(typed::<BTreeMap<String, String>>)
            .transpose()?;
        let entries = host.map(|values| {
            values
                .into_iter()
                .map(|(key, value)| {
                    let conflict = explicit.contains_key(&key);
                    (key, value, conflict)
                })
                .collect::<Vec<_>>()
        });
        let host_directories = host_paths(entries.as_deref(), |value| {
            host_path(root, value, b".chrono-harness/cache/")
        })
        .map_err(|error| match error {
            HostSelectionError::Empty => "empty bootstrap host environment selection".to_string(),
            HostSelectionError::Key(_) => {
                "invalid or conflicting bootstrap host environment selection".to_string()
            }
            HostSelectionError::Path(_, error) => error,
        })?;
        let entries = entries.as_deref().unwrap_or_default();
        crate::construction::execute_ordered(
            host_directories.len(),
            &mut crate::construction::NativeSteps(|index: usize| {
                environment.insert(
                    entries[index].0.as_str().into(),
                    host_directories[index].as_os_str().to_owned(),
                );
                Ok::<_, String>(())
            }),
        )?;
        Ok(Self {
            environment,
            host_directories,
            toolchain,
            incremental,
        })
    }

    /// 调用方先完成显式 prerequisites，再选择工具链及补齐缺少的组件。
    /// 不创建 host_directories；目录建立仍由源码构建调用方负责。
    // verus-boundary ec60956f815d2e401b00eef105f9a3a8af06656f453841c03896ec216bc7ae6e Supply native environment bindings, Rustup and version probes to prepare_sdk, sdk_environment, sdk_versions and compiler_environment.
    pub fn activate(
        self,
        root: &Path,
        declarations: Option<&Declarations>,
    ) -> Result<Selected, Failure> {
        let mut environment = self.environment;
        let path = environment
            .get(OsStr::new("PATH"))
            .map(|v| v.to_str().ok_or("non UTF-8 PATH"))
            .transpose()?;
        let rustup = resolve_program(root, "rustup", path)?;
        let install = |args: &[&str]| -> Result<(), Failure> {
            let status = bindings::command(root, &rustup, args, &environment)?
                .status()
                .map_err(|error| error.to_string())?;
            installed(status.success(), status)
        };
        let probe = |name: &str| {
            bindings::capture(
                root,
                &rustup,
                &["run", &self.toolchain, name, "--version"],
                &environment,
            )
        };
        let ready = |name| {
            probe(name)
                .map(|o| o.status.success())
                .map_err(Failure::from)
        };
        prepare_sdk(
            ready("cargo"),
            || {
                install(&[
                    "toolchain",
                    "install",
                    &self.toolchain,
                    "--profile",
                    "minimal",
                    "--component",
                    "rustfmt",
                ])
            },
            || ready("rustfmt"),
            || {
                install(&[
                    "component",
                    "add",
                    "--toolchain",
                    &self.toolchain,
                    "rustfmt",
                ])
            },
        )?;
        sdk_environment(
            &mut environment,
            &self.toolchain,
            self.incremental,
            |env, key, value| {
                env.insert(key.into(), value.into());
                env
            },
        );
        let bindings = declarations
            .map(|declared| declared.select(root, &rustup, &self.toolchain, &environment))
            .transpose()?;
        let version = |name: &str, selected: Option<&Executable>| -> Result<String, String> {
            let path = environment
                .get(OsStr::new("PATH"))
                .map(|v| v.to_str().ok_or("non UTF-8 PATH"))
                .transpose()?;
            version_text(selected.map(|e| e.version.as_str()), || {
                let executable = resolve_program(root, name, path)?;
                bindings::output_text(
                    bindings::capture(root, &executable, &["--version"], &environment)?,
                    name,
                )
            })
        };
        let (cargo, rustc) = sdk_versions(
            || version("cargo", bindings.as_ref().map(|value| &value.cargo)),
            || version("rustc", bindings.as_ref().map(|value| &value.rustc)),
        )?;
        let versions = Tools { cargo, rustc };
        if let Some(settings) =
            compiler_environment(bindings.as_ref().map(|b| b.rustc.path.as_str()))
        {
            for (key, value) in settings {
                environment.insert(key.into(), value.into());
            }
        }
        Ok(Selected {
            environment,
            versions,
            bindings,
        })
    }
}

/// 先解释绑定和全部环境，再允许安装；固定注册表字节由调用方提供。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 470d947f894aa5e9b0c82e0b0063f1374017e4e6044897d48a7a402cf966305d Pass the typed declaration parser, environment reader and native activator to activate_after_parse.
pub fn select(
    root: &Path,
    config: &[u8],
    native: &NativePlatform,
    registry: Option<&[u8]>,
    inherited: &Environment,
) -> Result<Selected, Failure> {
    activate_after_parse(
        Declarations::parse(config, native, registry),
        || Prepared::parse(root, config, inherited),
        |prepared, declarations| prepared.activate(root, declarations.as_ref()),
    )
}
