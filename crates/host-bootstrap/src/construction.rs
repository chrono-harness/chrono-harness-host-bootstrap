//! 源码构建报告的实际生产者；所有者保护、升级和共享交接由外层现役入口编排。
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    all_successful, artifact_identity::equal_text, execution::Operation, same_name_list,
    text_list_equal,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{all_successful, artifact_identity::equal_text, text_list_equal};

verus! {
pub trait ConstructionSteps<E> {
    spec fn trace(&self) -> Seq<(usize,Result<(),E>)>;
    fn run(&mut self,index:usize) -> (result:Result<(),E>)
        ensures final(self).trace()==old(self).trace().push((index,result));
}

pub open spec fn completed_prefix<E>(before:Seq<(usize,Result<(),E>)>,trace:Seq<(usize,Result<(),E>)>,n:int) -> bool {
    &&& 0<=n && before.len()+n<=trace.len() && trace.take(before.len() as int)==before
    &&& forall|i:int| 0<=i<n ==> (#[trigger] trace[before.len()+i]).0==i &&
        trace[before.len()+i].1.is_ok()
}

/// Only the failing operation can terminate a nonempty execution prefix early.
pub fn execute_ordered<E,T:ConstructionSteps<E>>(count:usize,steps:&mut T) -> (out:Result<(),E>)
    ensures ({
        let before=old(steps).trace();
        let trace=final(steps).trace();
        let n=trace.len()-before.len();
        if out.is_ok() { n==count && completed_prefix(before,trace,n) }
        else { 0<n<=count && completed_prefix(before,trace,n-1) && trace.last().0==n-1 && trace.last().1==out }
    }),
{
    let ghost before=steps.trace();
    assert(before.take(before.len() as int) =~= before);
    let mut i=0;
    while i<count
        invariant i<=count, before==old(steps).trace(), steps.trace().len()==before.len()+i,
            completed_prefix(before,steps.trace(),i as int),
        decreases count-i,
    {
        let ghost prior=steps.trace();
        let result=steps.run(i);
        assert(steps.trace()==prior.push((i,result)));
        assert(steps.trace().take(before.len() as int) =~= prior.take(before.len() as int));
        assert(completed_prefix(before,steps.trace(),i as int));
        assert(steps.trace().last()==(i,result));
        if let Err(error)=result {
            assert(steps.trace().last().1==Err::<(),E>(error));
            return Err(error);
        }
        i+=1;
    }
    Ok(())
}

pub enum Source { Cargo,Rustc,Configured,Unbound }

pub fn reuse_or_lookup<T,M,F:FnOnce()->M>(original:Option<T>,lookup:F) -> (action:Result<M,T>)
    requires lookup.requires(()),
    ensures match original {
        Some(row)=>action==Err(row),
        None=>action.is_ok() && lookup.ensures((),action->Ok_0),
    },
{
    match original {Some(row)=>Err(row),None=>Ok(lookup())}
}

pub fn step_source(tool:&str,bound:bool) -> (action:Source)
    ensures action==if !bound { Source::Unbound } else if tool@=="cargo"@ { Source::Cargo }
            else if tool@=="rustc"@ { Source::Rustc } else { Source::Configured },
{
    if !bound {return Source::Unbound;}
    if equal_text(tool,"cargo"){Source::Cargo}
    else if equal_text(tool,"rustc"){Source::Rustc} else {Source::Configured}
}

pub fn check_selected<F:FnOnce()->bool>(cargo:bool,rustc:F) -> (out:Result<(),&'static str>)
    requires rustc.requires(()),
    ensures out.is_ok() ==> cargo && rustc.ensures((),true),
        out.is_err() ==> (!cargo || rustc.ensures((),false)) && out->Err_0@=="bound executable changed during bootstrap"@,
{
    if !cargo || !rustc() {Err("bound executable changed during bootstrap")} else {Ok(())}
}

pub fn prerequisite_start(count:usize) -> (out:Result<(),&'static str>)
    ensures out==if count==0 { Ok(()) } else { Err("bootstrap prerequisites already started") },
{
    if count==0 {Ok(())} else {Err("bootstrap prerequisites already started")}
}

pub fn configured_path<'a,T,E,F:FnOnce(&'a str)->Result<T,E>,M:FnOnce()->E>(program:Option<&'a str>,missing:M,resolve:F)
    -> (out:Result<T,E>)
    requires missing.requires(()), forall|name:&'a str| resolve.requires((name,)),
    ensures match program {
        Some(name)=>resolve.ensures((name,),out),
        None=>out.is_err() && missing.ensures((),out->Err_0),
    },
{
    match program {None=>Err(missing()),Some(name)=>resolve(name)}
}


#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct BuildFailure {
    pub message: String,
    pub exit_code: Option<i32>,
}
#[cfg(verus_keep_ghost)]
impl vstd::std_specs::convert::FromSpecImpl<String> for BuildFailure {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(message: String) -> Self {
        Self { message, exit_code: None }
    }
}
impl From<String> for BuildFailure {
    fn from(message: String) -> (out: Self)
        ensures out.message@ == message@, out.exit_code == None,
    {
        Self {
            message,
            exit_code: None,
        }
    }
}

/// A failed build cannot be reported as shell success, including a recorded zero.
pub fn cli_result(result: Result<(),BuildFailure>) -> (out: (u8,Option<String>))
    ensures match result {
        Ok(()) => out == (0u8,None),
        Err(error) => out.1 == Some(error.message) && 1 <= out.0
            && out.0 as int == match error.exit_code {
                Some(code) if 1 <= code <= 255 => code as int,
                _ => 1int,
            },
    },
{
    match result {
        Ok(()) => (0,None),
        Err(error) => {
            let code = match error.exit_code {
                Some(code) if 1 <= code && code <= 255 => code as u8,
                _ => 1,
            };
            (code,Some(error.message))
        },
    }
}

pub fn diagnostic_exit<E, F: FnOnce(u8) -> E>(result: Result<u8,E>, observed: Option<i32>, mismatch: F)
    -> (out: Result<u8,E>)
    requires forall|code:u8| mismatch.requires((code,)),
    ensures match result {
        Err(error) => out == Err(error),
        Ok(code) => if observed == Some(code as i32) { out == Ok(code) }
            else { out.is_err() && mismatch.ensures((code,),out->Err_0) },
    },
{
    let wanted = result?;
    if observed == Some(wanted as i32) { Ok(wanted) }
    else { Err(mismatch(wanted)) }
}

/// Keep the original operation in the report even for a failing exit.
pub fn record_operation<F: FnOnce(&Operation) -> String>(
    records: &mut Vec<Operation>, record: Operation, describe: F,
) -> (out: Result<(), BuildFailure>)
    requires describe.requires((&record,)),
    ensures
        final(records)@ == old(records)@.push(record),
        out.is_ok() == (record.exit_code == 0),
        out.is_err() ==> out.unwrap_err().exit_code == Some(record.exit_code)
            && describe.ensures((&record,), out.unwrap_err().message),
{
    let exit_code = record.exit_code;
    let out = if exit_code == 0 {
        Ok(())
    } else {
        Err(BuildFailure { message: describe(&record), exit_code: Some(exit_code) })
    };
    records.push(record);
    out
}

/// Consume the one-shot SDK preparation only after all prerequisites ran in order.
pub fn take_prepared<T>(
    expected: &Vec<String>, names: &Vec<String>, codes: &Vec<i32>, prepared: &mut Option<T>,
) -> (result: Result<T, &'static str>)
    ensures ({
        let ready = same_name_list(expected@, names@) && names@.len() == codes@.len()
            && forall|i: int| 0 <= i < codes@.len() ==> codes@[i] == 0;
        if ready {
            *final(prepared) == None && match *old(prepared) {
                Some(sdk) => result == Ok(sdk),
                None => result == Err("bootstrap SDK selection already attempted"),
            }
        } else {
            *final(prepared) == *old(prepared)
                && result == Err("bootstrap prerequisites have not succeeded")
        }
    }),
{
    if !text_list_equal(expected, names) || names.len() != codes.len() || !all_successful(codes) {
        return Err("bootstrap prerequisites have not succeeded");
    }
    match prepared.take() {
        Some(sdk) => Ok(sdk),
        None => Err("bootstrap SDK selection already attempted"),
    }
}

/// Only the participation program may inherit an adopted owner source.
pub fn install_source<T>(destination: &str, program: &str, built: T, adopted: Option<T>)
    -> (choice: (T, bool))
    ensures
        choice.1 == (destination@ == program@),
        choice.0 == if destination@ == program@ && adopted.is_some() {
            adopted.unwrap()
        } else {
            built
        },
{
    if equal_text(destination, program) {
        match adopted { Some(source) => (source, true), None => (built, true) }
    } else {
        (built, false)
    }
}

/// Preserve the operation failure before diagnosing an incomplete successful build.
pub fn complete_outcome<E>(outcome: Result<(), E>, complete: bool) -> (result: Result<(), Option<E>>)
    ensures result == match outcome {
        Err(error) => Err(Some(error)),
        Ok(()) => if complete { Ok(()) } else { Err(None) },
    },
{
    match outcome {
        Err(error) => Err(Some(error)),
        Ok(()) if !complete => Err(None),
        Ok(()) => Ok(()),
    }
}

pub fn published_slot<'a>(declared: Option<&'a str>, passed: bool) -> (slot: Option<&'a str>)
    ensures slot == (if passed { declared } else { None }),
{
    if passed { declared } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::files::{file_identity, resolve_program};
#[cfg(not(verus_keep_ghost))]
use crate::retention;
#[cfg(not(verus_keep_ghost))]
use crate::{
    bindings::{Declarations, Environment},
    environment::{Failure, Prepared, Selected},
    execution::{Method, Operation, run_operation},
    profile::{Loaded, Profile, path},
    source::{self, SourceIdentity, SourceObservation},
    verified_bindings::{self as policy, BuildStatus},
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    ffi::OsStr,
    fs::{self, OpenOptions},
    io::Write,
    os::unix::process::ExitStatusExt,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
impl From<&str> for BuildFailure {
    // verus-boundary b56e1cc9ddc781f714f5aa8b59ec559a2d48dc7b063e24b23dd5ef9e16519632 Borrowed text forwards to the verified owned conversion.
    fn from(message: &str) -> Self {
        message.to_owned().into()
    }
}
#[cfg(not(verus_keep_ghost))]
impl From<Failure> for BuildFailure {
    // verus-boundary 2da21151847e9c36f37f428785af0f060b455101e123bbf558d3bc91e779b552 Pass the Unix exit code, signal and display text to from_setup.
    fn from(failure: Failure) -> Self {
        crate::environment::from_setup(failure, |status| {
            (
                Failure::Installer(status).to_string(),
                status.code(),
                status.signal(),
            )
        })
    }
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Installed {
    pub path: String,
    pub sha256: String,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Report {
    pub schema: String,
    pub config: String,
    pub host_root: String,
    pub status: BuildStatus,
    pub registrations: BTreeMap<String, String>,
    pub versions: BTreeMap<String, String>,
    pub environment: BTreeMap<String, Option<String>>,
    pub operations: Vec<Operation>,
    pub installed: Vec<Installed>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub executables: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub selection: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub host_environment: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub owner_stage: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<SourceIdentity>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
pub struct Construction<'a> {
    pub root: &'a Path,
    pub profile: Profile,
    pub directory: PathBuf,
    pub report: Report,
    operations: BTreeMap<String, Method>,
    declarations: Declarations,
    prepared: Option<Prepared>,
    selected: Option<Selected>,
    before: SourceObservation,
    inherited: Environment,
    owner_source: Option<PathBuf>,
    publication: Option<retention::Publication>,
    inputs: retention::Scope,
}

#[cfg(not(verus_keep_ghost))]
pub struct Published {
    pub original: PathBuf,
    pub report: Report,
    pub outcome: Result<(), BuildFailure>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary aade3033bf3830b7656ce7f4d333b360af5825fffa22e4eb6ac5dab628916422 Read the OsStr environment entry and transcode it to UTF-8.
fn environment_text(environment: &Environment, key: &str) -> Result<Option<String>, String> {
    environment
        .get(OsStr::new(key))
        .map(|value| {
            value
                .to_str()
                .map(str::to_owned)
                .ok_or_else(|| format!("non UTF-8 {key}"))
        })
        .transpose()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 763aed84fe4a7ef198af4cb199dcba2a1cc67f7c46a05fee38ef2c62be11235b Read the configured program and native PATH and supply resolve_program to configured_path.
fn configured(
    root: &Path,
    name: &str,
    tools: &BTreeMap<String, String>,
    environment: &Environment,
) -> Result<PathBuf, String> {
    configured_path(
        tools.get(name).map(String::as_str),
        || format!("missing configured bootstrap tool: {name}"),
        |program| {
            let search = environment
                .get(OsStr::new("PATH"))
                .map(|value| value.to_str().ok_or("non UTF-8 PATH"))
                .transpose()?;
            resolve_program(root, program, search)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
struct NativeSteps<F>(F);

#[cfg(not(verus_keep_ghost))]
impl<E, F: FnMut(usize) -> Result<(), E>> ConstructionSteps<E> for NativeSteps<F> {
    // verus-boundary c5c2d2b7932cf6dda0a6397ab2402c9e55b88ef5e7bdc65ccec0441d06cd3176 Invoke one mutable native callback for the index selected by execute_ordered and return its unmodified result.
    fn run(&mut self, index: usize) -> Result<(), E> {
        (self.0)(index)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f6fd57750254878ff2726f5f9a062a080d6406073170d98ba89fa01eed4623c4 Pass the process streams to run_operation and its original record to record_operation.
fn execute(
    root: &Path,
    directory: &Path,
    report: &mut Report,
    method: &Method,
    executable: &Path,
    environment: &Environment,
    stdout: &mut (impl Write + Send),
    stderr: &mut (impl Write + Send),
) -> Result<(), BuildFailure> {
    let record = run_operation(
        root,
        directory,
        report.operations.len(),
        method,
        executable,
        environment,
        stdout,
        stderr,
    )?;
    record_operation(&mut report.operations, record, |operation| {
        format!(
            "bootstrap operation {} failed with exit {}: {:?}",
            method.operation, operation.exit_code, operation.argv
        )
    })
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Construction<'a> {
    pub fn begin(
        root: &'a Path,
        loaded: Loaded,
        inherited: &Environment,
    ) -> Result<Self, BuildFailure> {
        let host_root = root.to_str().ok_or("non UTF-8 host root")?.to_owned();
        let before = source::observe(root, inherited);
        let parent = match &loaded.profile.report_path {
            Some(_) => loaded
                .profile
                .report_destination(root)?
                .parent()
                .ok_or("missing bootstrap report parent")?
                .to_owned(),
            None => crate::files::checked_path(root, ".chrono-harness/state")?,
        };
        fs::create_dir_all(&parent).map_err(|error| error.to_string())?;
        let inputs = retention::scope(root)?;
        let (directory, publication) = inputs.create(
            root,
            &parent,
            "bootstrap-",
            "check-original",
            json!({"publication":"started","completion":"not-established"}),
        )?;
        if publication.is_some() {
            inputs.diagnostic(
                directory
                    .strip_prefix(root)
                    .map_err(|e| e.to_string())?
                    .to_str()
                    .ok_or("non UTF-8 bootstrap directory")?,
            )?;
        }
        let report = Report {
            schema: "chrono-bootstrap-result/v1".into(),
            config: loaded.config,
            host_root,
            status: BuildStatus::Failed,
            registrations: loaded.registrations,
            versions: BTreeMap::new(),
            environment: BTreeMap::new(),
            operations: vec![],
            installed: vec![],
            executables: None,
            selection: None,
            host_environment: None,
            owner_stage: None,
            source: None,
            error: None,
        };
        Ok(Self {
            root,
            profile: loaded.profile,
            directory,
            report,
            operations: loaded.operations,
            declarations: loaded.declarations,
            prepared: Some(loaded.prepared),
            selected: None,
            before,
            inherited: inherited.clone(),
            owner_source: None,
            publication,
            inputs,
        })
    }

    // verus-boundary 21749a1a4378736c3c81fa32fb47b9be708a9817af1e2194584e04a203173d5c Adapt configured tool paths and process streams to prerequisite_start and execute_ordered.
    pub fn prerequisites(
        &mut self,
        stdout: &mut (impl Write + Send),
        stderr: &mut (impl Write + Send),
    ) -> Result<(), BuildFailure> {
        prerequisite_start(self.report.operations.len())?;
        execute_ordered(
            self.profile.prerequisites.len(),
            &mut NativeSteps(|index: usize| {
                let name = &self.profile.prerequisites[index];
                let method = &self.operations[name];
                let executable = configured(
                    self.root,
                    &method.tool,
                    &self.profile.tools,
                    &self.inherited,
                )?;
                execute(
                    self.root,
                    &self.directory,
                    &mut self.report,
                    method,
                    &executable,
                    &self.inherited,
                    stdout,
                    stderr,
                )
            }),
        )
    }

    pub fn select(&mut self) -> Result<(), BuildFailure> {
        let names = self
            .report
            .operations
            .iter()
            .map(|row| row.operation.clone())
            .collect();
        let codes = self
            .report
            .operations
            .iter()
            .map(|row| row.exit_code)
            .collect();
        let prepared = take_prepared(
            &self.profile.prerequisites,
            &names,
            &codes,
            &mut self.prepared,
        )?;
        for directory in &prepared.host_directories {
            fs::create_dir_all(directory).map_err(|error| error.to_string())?;
        }
        let selected = prepared.activate(self.root, Some(&self.declarations))?;
        self.report
            .versions
            .insert("cargo".into(), selected.versions.cargo.clone());
        self.report
            .versions
            .insert("rustc".into(), selected.versions.rustc.clone());
        for key in [
            "RUSTUP_TOOLCHAIN",
            "CARGO_INCREMENTAL",
            "RUSTC",
            "RUSTC_WRAPPER",
            "RUSTC_WORKSPACE_WRAPPER",
        ] {
            self.report
                .environment
                .insert(key.into(), environment_text(&selected.environment, key)?);
        }
        if let Some(bindings) = &selected.bindings {
            self.report.executables = Some(json!([bindings.cargo, bindings.rustc]));
            self.report.selection = Some(
                json!({"toolchain":self.profile.rust_toolchain,"cargo":bindings.cargo.path,
                "rustc":bindings.rustc.path,"compiler":environment_text(&selected.environment,"RUSTC")?}),
            );
        }
        if let Some(values) = &self.profile.host_environment {
            self.report.host_environment = Some(values.clone());
            for key in values.keys() {
                self.report
                    .environment
                    .insert(key.clone(), environment_text(&selected.environment, key)?);
            }
        }
        self.selected = Some(selected);
        Ok(())
    }

    // verus-boundary 1411ea95521f46775f5dd409422e3048663a6d918ba18fcc28fd7e9fe44000ad Provide the empty native reuse table to operations_with_reuse for the direct build.
    pub fn operations(
        &mut self,
        stdout: &mut (impl Write + Send),
        stderr: &mut (impl Write + Send),
    ) -> Result<(), BuildFailure> {
        self.operations_with_reuse(&BTreeMap::new(), stdout, stderr)
    }

    // verus-boundary 3ee67e68a7c709db58ffe74e011561fbd4b19e229ec8d1a4465cbf617aaf2d01 Obtain the owner reuse table and selected source for operations_with_reuse.
    pub fn operations_reusing_owner(
        &mut self,
        native: &crate::bindings::NativePlatform,
        stdout: &mut (impl Write + Send),
        stderr: &mut (impl Write + Send),
    ) -> Result<(), BuildFailure> {
        let reuse = crate::owner::reuse_construction(
            self.root,
            &self.inherited,
            native,
            &self.profile,
            &self.report,
            &self.before,
        )?;
        self.owner_source = reuse.source;
        self.operations_with_reuse(&reuse.operations, stdout, stderr)
    }

    // verus-boundary f75c7143dffd4e2e56dcd13c1b42261e4fbd801df4c4994856aab95dbe268ecc Adapt SDK bindings, retained operation records and process observations to execute_ordered, reuse_or_lookup, step_source and check_selected.
    fn operations_with_reuse(
        &mut self,
        reused: &BTreeMap<String, Operation>,
        stdout: &mut (impl Write + Send),
        stderr: &mut (impl Write + Send),
    ) -> Result<(), BuildFailure> {
        let selected = self
            .selected
            .as_ref()
            .ok_or("bootstrap SDK has not been selected")?;
        execute_ordered(
            self.profile.operations.len(),
            &mut NativeSteps(|index: usize| {
                let name = &self.profile.operations[index];
                let method = match reuse_or_lookup(reused.get(name), || &self.operations[name]) {
                    Ok(method) => method,
                    Err(row) => {
                        self.report.operations.push(row.clone());
                        return Ok(());
                    }
                };
                let bindings = selected.bindings.as_ref();
                let executable = match step_source(&method.tool, bindings.is_some()) {
                    Source::Unbound => {
                        return Err(BuildFailure::from("bootstrap executable bindings missing"));
                    }
                    Source::Cargo => PathBuf::from(&bindings.expect("bound Cargo").cargo.path),
                    Source::Rustc => PathBuf::from(&bindings.expect("bound rustc").rustc.path),
                    Source::Configured => configured(
                        self.root,
                        &method.tool,
                        &self.profile.tools,
                        &selected.environment,
                    )?,
                };
                execute(
                    self.root,
                    &self.directory,
                    &mut self.report,
                    method,
                    &executable,
                    &selected.environment,
                    stdout,
                    stderr,
                )
            }),
        )?;
        let current = self.declarations.select(
            self.root,
            &resolve_program(
                self.root,
                "rustup",
                environment_text(&selected.environment, "PATH")?.as_deref(),
            )?,
            &self.profile.rust_toolchain,
            &selected.environment,
        )?;
        let original = selected
            .bindings
            .as_ref()
            .ok_or("bootstrap executable bindings missing")?;
        check_selected(
            policy::selected_matches(&current.cargo, &original.cargo, false),
            || policy::selected_matches(&current.rustc, &original.rustc, false),
        )?;
        Ok(())
    }

    /// 调用方先执行现役所有者的安装判定，再传入实际采用的 source。
    pub fn install_tool(&mut self, source: &Path, destination: &str) -> Result<(), BuildFailure> {
        let target = path(self.root, destination, b".chrono-harness/bin/")?;
        let (source, owner) = install_source(
            destination,
            &self.profile.participation.program,
            source,
            self.owner_source.as_deref(),
        );
        if !source.is_file() {
            return Err(format!("missing built tool: {}", source.display()).into());
        }
        if owner {
            crate::owner::check_shared_install(
                self.root,
                &self.inherited,
                &self.profile,
                source,
                &target,
            )?;
            if target.exists() && file_identity(source)?.0 == file_identity(&target)?.0 {
                self.report.installed.push(Installed {
                    path: destination.into(),
                    sha256: file_identity(&target)?.0,
                });
                return Ok(());
            }
        }
        let parent = target.parent().ok_or("missing install parent")?;
        fs::create_dir_all(parent).map_err(|error| error.to_string())?;
        let temporary =
            tempfile::NamedTempFile::new_in(parent).map_err(|error| error.to_string())?;
        fs::copy(source, temporary.path()).map_err(|error| error.to_string())?;
        temporary
            .persist(&target)
            .map_err(|error| error.to_string())?;
        self.report.installed.push(Installed {
            path: destination.into(),
            sha256: file_identity(&target)?.0,
        });
        Ok(())
    }

    /// 成功还须具备全部原操作、安装和 owner stage，调用方的 Ok 不能代替完成事实。
    pub fn stage_owner(&mut self, previous: &crate::owner::Binding) -> Result<(), BuildFailure> {
        let report_directory = self
            .directory
            .strip_prefix(self.root)
            .map_err(|e| e.to_string())?
            .to_str()
            .ok_or("non UTF-8 bootstrap directory")?;
        let stage = crate::owner::stage(
            self.root,
            &self.inherited,
            &self.profile,
            previous,
            report_directory,
        )?;
        self.report.owner_stage =
            Some(serde_json::to_value(stage).map_err(|error| error.to_string())?);
        Ok(())
    }

    pub fn finish(mut self, outcome: Result<(), BuildFailure>) -> Result<Published, BuildFailure> {
        let mut expected = self.profile.prerequisites.clone();
        expected.extend(self.profile.operations.iter().cloned());
        let actual = self
            .report
            .operations
            .iter()
            .map(|row| row.operation.clone())
            .collect();
        let codes = self
            .report
            .operations
            .iter()
            .map(|row| row.exit_code)
            .collect();
        let installations = self
            .report
            .installed
            .iter()
            .map(|row| row.path.clone())
            .collect();
        let expected_installations = self
            .profile
            .install
            .iter()
            .map(|item| item.destination.clone())
            .collect();
        let complete = policy::construction_complete(
            &expected,
            &actual,
            &codes,
            &expected_installations,
            &installations,
            self.selected.is_some(),
            self.profile.owner_stage.is_some(),
            self.report.owner_stage.is_some(),
        );
        let outcome = complete_outcome(outcome, complete).map_err(|error| {
            error.unwrap_or_else(|| "bootstrap construction is incomplete".into())
        });
        self.report.status = policy::construction_status(outcome.is_err(), complete);
        self.report.error = outcome.as_ref().err().map(|error| error.message.clone());
        self.report.source = Some(source::source_identity(
            self.before,
            source::observe(self.root, &self.inherited),
        ));
        let raw = serde_json::to_vec_pretty(&self.report).map_err(|error| error.to_string())?;
        let original = self.directory.join("report.json");
        let publish = (|| -> Result<(), String> {
            let mut file = OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(&original)
                .map_err(|error| error.to_string())?;
            file.write_all(&raw)
                .and_then(|_| file.write_all(b"\n"))
                .and_then(|_| file.sync_all())
                .map_err(|error| error.to_string())?;
            let directory = self
                .directory
                .strip_prefix(self.root)
                .map_err(|e| e.to_string())?
                .to_str()
                .ok_or("non UTF-8 bootstrap directory")?;
            let slot = published_slot(self.profile.report_path.as_deref(), outcome.is_ok());
            let adopted = self.publication.is_some();
            let dependencies: Vec<String> = self
                .report
                .operations
                .iter()
                .flat_map(|operation| {
                    [&operation.stdout.path, &operation.stderr.path]
                        .into_iter()
                        .chain(operation.reused_from.iter().map(|original| &original.path))
                })
                .map(String::as_str)
                .chain(
                    self.report
                        .owner_stage
                        .iter()
                        .filter_map(|stage| stage["staged"]["path"].as_str()),
                )
                .filter(|path| !path.starts_with(&format!("{directory}/")))
                .map(str::to_owned)
                .collect();
            // Protect both generations and all explicitly reused originals before
            // releasing the producer or replacing the selected report bytes.
            if adopted {
                if let Some(slot) = slot {
                    self.inputs.reference(slot, directory, &dependencies)?;
                } else {
                    self.inputs.dependencies(directory, &dependencies)?;
                }
            }
            if let Some(publication) = self.publication.take() {
                let completion = publication
                    .complete(json!({"status":self.report.status,"error":self.report.error}));
                let diagnostic = if outcome.is_err() || completion.is_err() {
                    self.inputs.diagnostic(directory)
                } else {
                    Ok(())
                };
                match (completion, diagnostic) {
                    (Err(primary), Err(secondary)) => {
                        return Err(format!("{primary}; diagnostic retention: {secondary}"));
                    }
                    (Err(error), _) | (_, Err(error)) => return Err(error),
                    _ => (),
                }
            }
            if let Some(slot) = slot {
                let mut selected = OpenOptions::new()
                    .create(true)
                    .truncate(true)
                    .write(true)
                    .open(self.profile.report_destination(self.root)?)
                    .map_err(|error| error.to_string())?;
                selected
                    .write_all(&raw)
                    .and_then(|_| selected.write_all(b"\n"))
                    .and_then(|_| selected.sync_all())
                    .map_err(|error| error.to_string())?;
                if adopted {
                    self.inputs.settle(slot, directory)?;
                }
            }
            Ok(())
        })();
        if let Err(error) = publish {
            return Err(BuildFailure {
                message: format!(
                    "{}cannot publish bootstrap report {}: {error}",
                    outcome
                        .as_ref()
                        .err()
                        .map(|error| format!("{}; ", error.message))
                        .unwrap_or_default(),
                    original.display()
                ),
                exit_code: outcome.as_ref().err().and_then(|error| error.exit_code),
            });
        }
        Ok(Published {
            original,
            report: self.report,
            outcome,
        })
    }
}
