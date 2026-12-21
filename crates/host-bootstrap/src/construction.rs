//! 源码构建报告的实际生产者；所有者保护、升级和共享交接由外层现役入口编排。
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    all_successful, artifact_identity::equal_text, byte_prefix, execution::Operation,
    same_name_list, text_list_equal,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{
    all_successful, artifact_identity::equal_text, byte_prefix, text_list_equal,
};

verus! {
/// A retained observation completes the step without resolving or launching a tool.
pub fn dispatch_operation<R,M,S,E,L,A,X>(state:S, retained:Option<R>, lookup:L, append:A, execute:X)
    -> (out:Result<(),E>)
    where L:FnOnce()->M, A:FnOnce(S,R), X:FnOnce(S,M)->Result<(),E>,
    requires lookup.requires(()), forall|r:R| append.requires((state,r)),
        forall|m:M| execute.requires((state,m)),
    ensures match retained {
        Some(row) => out == Ok(()) && append.ensures((state,row),()),
        None => exists|method:M| #[trigger] lookup.ensures((),method)
            && execute.ensures((state,method),out),
    },
{
    match reuse_or_lookup(retained,lookup) {
        Err(row) => { append(state,row); Ok(()) },
        Ok(method) => execute(state,method),
    }
}

pub fn step_program<B,P,C,R,F>(tool:&str, bindings:Option<B>, cargo:C, rustc:R, configured:F)
    -> (out:Result<P,String>)
    where C:FnOnce(B)->P, R:FnOnce(B)->P, F:FnOnce()->Result<P,String>,
    requires forall|b:B| cargo.requires((b,)) && rustc.requires((b,)), configured.requires(()),
    ensures match bindings {
        None => out.is_err() && out->Err_0@ == "bootstrap executable bindings missing"@,
        Some(b) => if tool@ == "cargo"@ { out.is_ok() && cargo.ensures((b,),out->Ok_0) }
            else if tool@ == "rustc"@ { out.is_ok() && rustc.ensures((b,),out->Ok_0) }
            else { configured.ensures((),out) },
    },
{
    match step_source(tool,bindings.is_some()) {
        Source::Unbound => Err("bootstrap executable bindings missing".to_string()),
        Source::Cargo => Ok(cargo(bindings.unwrap())),
        Source::Rustc => Ok(rustc(bindings.unwrap())),
        Source::Configured => configured(),
    }
}

pub fn adopt_reuse<T,R,E>(source:&mut Option<T>, query:Result<(Option<T>,R),E>) -> (out:Result<R,E>)
    ensures match query {
        Err(e) => out == Err(e) && *final(source) == *old(source),
        Ok((next,rows)) => out == Ok(rows) && *final(source) == next,
    },
{
    let (next,rows) = query?;
    *source = next;
    Ok(rows)
}

pub fn configured_parent<T>(parent:Option<T>) -> (out:Result<T,&'static str>)
    ensures out == match parent {
        None => Err("missing bootstrap report parent"), Some(p) => Ok(p),
    },
{
    match parent { Some(p) => Ok(p), None => Err("missing bootstrap report parent") }
}

/// Keep the SDK unavailable until both fragments have been recorded successfully.
pub fn record_selection<B,H,S,E,F,G>(state:S, bindings:Option<B>, host:Option<H>,
    record:F, environment:G) -> (out:Result<(),E>)
    where F:FnOnce(S,B)->Result<S,E>, G:FnOnce(S,H)->Result<(),E>,
    requires forall|b:B| record.requires((state,b)),
        forall|s:S,h:H| environment.requires((s,h)),
    ensures match bindings {
        None => match host { Some(h) => environment.ensures((state,h),out), None => out == Ok(()) },
        Some(b) => (out.is_err() && record.ensures((state,b),Err::<S,E>(out->Err_0)))
            || (exists|next:S| #[trigger] record.ensures((state,b),Ok::<S,E>(next))
                && match host { Some(h) => environment.ensures((next,h),out), None => out == Ok(()) }),
    },
{
    let next = match bindings { Some(b) => record(state,b)?, None => state };
    match host { Some(h) => environment(next,h), None => Ok(()) }
}

pub fn selected_sdk<T>(selected:Option<T>) -> (out:Result<T,&'static str>)
    ensures out == match selected {
        None => Err("bootstrap SDK has not been selected"), Some(t) => Ok(t),
    },
{
    match selected {
        None => Err("bootstrap SDK has not been selected"), Some(t) => Ok(t),
    }
}

pub fn replace_target<E,F:FnOnce()->Result<(),E>>(keep:Result<bool,E>, replace:F) -> (out:Result<(),E>)
    requires replace.requires(()),
    ensures match keep {
        Err(e) => out == Err(e), Ok(true) => out == Ok(()), Ok(false) => replace.ensures((),out),
    },
{
    if keep? { Ok(()) } else { replace() }
}

pub fn reuse_target<E,F:FnOnce()->Result<(String,String),E>>(exists:bool,observe:F) -> (out:Result<bool,E>)
    requires observe.requires(()),
    ensures if !exists {out==Ok(false)} else {match out {
        Err(e)=>observe.ensures((),Err::<(String,String),E>(e)),
        Ok(keep)=>exists|ids:(String,String)| #[trigger] observe.ensures((),Ok::<(String,String),E>(ids))
            && keep==(ids.0@==ids.1@),
    }},
{
    if !exists {return Ok(false);}
    let ids=observe()?;
    assert(observe.ensures((),Ok::<(String,String),E>(ids)));
    Ok(equal_text(ids.0.as_str(),ids.1.as_str()))
}

/// Conditional filesystem effects never consume a failed admission.
pub fn apply_if<E,F:FnOnce()->Result<(),E>>(needed:Result<bool,E>,effect:F) -> (out:Result<(),E>)
    requires effect.requires(()),
    ensures match needed {Err(e)=>out==Err(e),Ok(false)=>out==Ok(()),Ok(true)=>effect.ensures((),out)},
{
    if needed? {effect()} else {Ok(())}
}

pub fn report_parent<T,E,F:FnOnce()->Result<T,E>,G:FnOnce()->Result<T,E>>(
    declared:bool,configured:F,state:G) -> (out:Result<T,E>)
    requires configured.requires(()),state.requires(()),
    ensures if declared {configured.ensures((),out)} else {state.ensures((),out)},
{
    if declared {configured()} else {state()}
}

pub fn store_stage<T,U,E,F:FnOnce(T)->Result<U,E>>(slot:&mut Option<U>,stage:Result<T,E>,encode:F)
    -> (out:Result<(),E>)
    requires forall|value:T| encode.requires((value,)),
    ensures out.is_err() ==> *final(slot)==*old(slot),
        match stage {
            Err(e)=>out==Err(e),
            Ok(value)=>match out {
                Err(e)=>encode.ensures((value,),Err::<U,E>(e)),
                Ok(())=>final(slot).is_some() && encode.ensures((value,),Ok::<U,E>(final(slot)->Some_0)),
            },
        },
{
    let encoded=encode(stage?)?;
    *slot=Some(encoded);
    Ok(())
}


pub fn keep_installed<E,F,C,S>(file:bool,owner:bool,missing:F,check:C,same:S) -> (out:Result<bool,E>)
    where F:FnOnce()->E,C:FnOnce()->Result<(),E>,S:FnOnce()->Result<bool,E>,
    requires missing.requires(()),check.requires(()),same.requires(()),
    ensures if !file {out.is_err() && missing.ensures((),out->Err_0)}
        else if !owner {out==Ok(false)}
        else { (out.is_err() && check.ensures((),Err::<(),E>(out->Err_0)))
            || (check.ensures((),Ok::<(),E>(())) && same.ensures((),out)) },
{
    if !file {return Err(missing());}
    if !owner {return Ok(false);}
    check()?;
    same()
}

pub fn completion_diagnostic<F:FnOnce()->Option<String>>(
    failed:bool,completion:Result<(),String>,diagnose:F) -> (out:Result<(),String>)
    requires diagnose.requires(()),
    ensures if !failed && completion.is_ok() {out==Ok(())}
        else if completion.is_ok() {match out {
            Ok(())=>diagnose.ensures((),None::<String>),
            Err(e)=>diagnose.ensures((),Some(e)),
        }}
        else {out.is_err() && (
            (diagnose.ensures((),None::<String>) && out==completion)
            || exists|secondary:String| #[trigger] diagnose.ensures((),Some(secondary)) &&
                out->Err_0@==completion->Err_0@+"; diagnostic retention: "@+secondary@
        )},
{
    if !failed && completion.is_ok() { return Ok(()); }
    let Some(secondary)=diagnose() else {return completion;};
    assert(diagnose.ensures((),Some(secondary)));
    if let Err(mut primary)=completion {
        primary.push_str("; diagnostic retention: ");
        primary.push_str(secondary.as_str());
        return Err(primary);
    }
    Err(secondary)
}

pub fn publish_selected<T:Copy,E,W:FnOnce(T)->Result<(),E>,S:FnOnce(T)->Result<(),E>>(
    slot:Option<T>,adopted:bool,write:W,settle:S) -> (out:Result<(),E>)
    requires forall|t:T| write.requires((t,)),forall|t:T| settle.requires((t,)),
    ensures match slot {
        None=>out==Ok(()),
        Some(t)=>(out.is_err() && write.ensures((t,),out)) ||
            (write.ensures((t,),Ok::<(),E>(())) && (if adopted { settle.ensures((t,),out) } else {out==Ok(())})),
    },
{
    if let Some(t)=slot {
        write(t)?;
        if adopted {return settle(t);}
    }
    Ok(())
}

pub fn protect_report<T:Copy,E,R,D>(adopted:bool,slot:Option<T>,reference:R,dependencies:D)
    -> (out:Result<(),E>)
    where R:FnOnce(T)->Result<(),E>, D:FnOnce()->Result<(),E>,
    requires forall|t:T| reference.requires((t,)),dependencies.requires(()),
    ensures if !adopted {out==Ok(())} else {match slot {
        Some(t)=>reference.ensures((t,),out), None=>dependencies.ensures((),out),
    }},
{
    if !adopted {return Ok(());}
    match slot {Some(t)=>reference(t),None=>dependencies()}
}

/// Only descendants of the new report directory are already protected by its lease.
pub fn external_dependency(directory:&[u8], path:&[u8]) -> (retain:bool)
    ensures retain == !(directory.len() < path.len() && path[directory.len() as int] == 47
        && forall|i:int| 0 <= i < directory.len() ==> path[i] == directory[i]),
{
    !(directory.len() < path.len() && path[directory.len()] == 47 && byte_prefix(path,directory))
}

/// A failed protection step leaves the publication live. Never select the new
/// report if completing the publication or retaining its diagnostics failed.
pub fn publish_after_protection<E,P,C,S>(protected:Result<(),E>, publication:&mut Option<P>,
    complete:C, select:S) -> (out:Result<(),E>)
    where C:FnOnce(P)->Result<(),E>, S:FnOnce()->Result<(),E>,
    requires forall|p:P| complete.requires((p,)), select.requires(()),
    ensures match protected {
        Err(e) => out == Err(e) && *final(publication) == *old(publication),
        Ok(()) => final(publication).is_none() && match *old(publication) {
            None => select.ensures((),out),
            Some(p) => (out.is_err() && complete.ensures((p,),out))
                || (complete.ensures((p,),Ok::<(),E>(())) && select.ensures((),out)),
        },
    },
{
    protected?;
    if let Some(p) = publication.take() { complete(p)?; }
    select()
}

pub fn publication_result<F:FnOnce(String)->String>(failure:Option<&BuildFailure>, publish:Result<(),String>,
    explain:F) -> (out:Result<(),BuildFailure>)
    requires forall|s:String| explain.requires((s,)),
    ensures match publish {
        Ok(()) => out == Ok(()),
        Err(e) => out.is_err() && exists|message:String| #[trigger] explain.ensures((e,),message)
            && match failure {
                Some(prior) => out->Err_0.exit_code == prior.exit_code
                    && out->Err_0.message@ == prior.message@ + "; "@ + message@,
                None => out->Err_0.exit_code.is_none() && out->Err_0.message == message,
            },
    },
{
    match publish {
        Ok(()) => Ok(()),
        Err(e) => Err(publication_failure(failure,explain(e))),
    }
}

pub fn publication_failure(failure:Option<&BuildFailure>,explanation:String) -> (out:BuildFailure)
    ensures match failure {
        Some(original)=>out.exit_code==original.exit_code && out.message@==original.message@+"; "@+explanation@,
        None=>out.exit_code.is_none() && out.message==explanation,
    },
{
    match failure {
        Some(original)=>{
            let mut message=original.message.clone();
            message.push_str("; ");
            message.push_str(explanation.as_str());
            BuildFailure{exit_code:original.exit_code,message}
        },
        None=>BuildFailure{exit_code:None,message:explanation},
    }
}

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

/// Only a missing logging configuration permits direct execution.
pub fn dispatch_logging<E, D: FnOnce() -> u8, L: FnOnce() -> Result<u8, E>>(
    config: Result<(), (bool, E)>, direct: D, logged: L,
) -> (out: Result<u8, E>)
    requires direct.requires(()), logged.requires(()),
    ensures match config {
        Err((true, _)) => out.is_ok() && direct.ensures((),out->Ok_0),
        Err((false, error)) => out == Err(error),
        Ok(()) => logged.ensures((),out),
    },
{
    match config {
        Err((true, _)) => Ok(direct()),
        Err((false, error)) => Err(error),
        Ok(()) => logged(),
    }
}

/// A diagnostic must reach the writer before the exit record can be sent.
pub fn write_events<W, D, P, X>(
    writer: W, status: u8, message: Option<String>, diagnostic: D, print: P, exit: X,
) -> (out: Result<u8, String>)
    where D: FnOnce(W, &String) -> Result<W, String>, P: FnOnce(String),
        X: FnOnce(W, u8) -> Result<(), String>,
    requires
        forall|w:W, m:&String| diagnostic.requires((w,m)),
        forall|m:String| print.requires((m,)),
        forall|w:W, code:u8| exit.requires((w,code)),
    ensures
        out.is_ok() ==> out->Ok_0 == status,
        match message {
            None => exit.ensures((writer,status), match out {
                Ok(_) => Ok(()), Err(e) => Err(e),
            }),
            Some(m) => (out.is_err() && diagnostic.ensures((writer,&m),Err::<W,String>(out->Err_0)))
                || (exists|w:W| #[trigger] diagnostic.ensures((writer,&m),Ok::<W,String>(w)) &&
                    print.ensures((m,),()) && exit.ensures((w,status),match out {
                        Ok(_) => Ok(()), Err(e) => Err(e),
                    })),
        },
{
    let ready = match message {
        None => writer,
        Some(m) => {
            let next = diagnostic(writer, &m)?;
            print(m);
            next
        }
    };
    exit(ready, status)?;
    Ok(status)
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
// verus-boundary eb69de1215124aef02be69d6474be672846f350d330dddc455c0f61e784dd7e4 Pass native program and PATH observations to configured_path and adoption_search.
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
            let search = crate::owner::adoption_search(
                environment
                    .get(OsStr::new("PATH"))
                    .map(|value| value.to_str()),
            )?;
            resolve_program(root, program, search)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct NativeSteps<F>(pub(crate) F);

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
    // verus-boundary b98f6ad29da7d0beafd037f038877907555ea904ed071b355218918eef3cff21 Supply native source, directories and retention leases for report_parent, configured_parent and apply_if.
    pub fn begin(
        root: &'a Path,
        loaded: Loaded,
        inherited: &Environment,
    ) -> Result<Self, BuildFailure> {
        let host_root = root.to_str().ok_or("non UTF-8 host root")?.to_owned();
        let before = source::observe(root, inherited);
        let parent = report_parent(
            loaded.profile.report_path.is_some(),
            || {
                let target = loaded.profile.report_destination(root)?;
                Ok(configured_parent(target.parent())?.to_owned())
            },
            || crate::files::checked_path(root, ".chrono-harness/state"),
        )?;
        fs::create_dir_all(&parent).map_err(|error| error.to_string())?;
        let inputs = retention::scope(root)?;
        let (directory, publication) = inputs.create(
            root,
            &parent,
            "bootstrap-",
            "check-original",
            json!({"publication":"started","completion":"not-established"}),
        )?;
        apply_if(Ok(publication.is_some()), || {
            inputs.diagnostic(
                directory
                    .strip_prefix(root)
                    .map_err(|e| e.to_string())?
                    .to_str()
                    .ok_or("non UTF-8 bootstrap directory")?,
            )
        })?;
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

    // verus-boundary 49e3b5079310d00cfb0fb04f384b99a6090efdf4699730eaa8d8a81836bc3f70 Supply directory operations and environment and JSON recording callbacks to take_prepared, execute_ordered and record_selection.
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
        execute_ordered(
            prepared.host_directories.len(),
            &mut NativeSteps(|index: usize| {
                fs::create_dir_all(&prepared.host_directories[index])
                    .map_err(|error| error.to_string())
            }),
        )?;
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
        record_selection(
            &mut self.report,
            selected.bindings.as_ref(),
            self.profile.host_environment.as_ref(),
            |report, bindings| {
                report.executables = Some(json!([bindings.cargo, bindings.rustc]));
                report.selection = Some(
                    json!({"toolchain":self.profile.rust_toolchain,"cargo":bindings.cargo.path,
                    "rustc":bindings.rustc.path,"compiler":environment_text(&selected.environment,"RUSTC")?}),
                );
                Ok(report)
            },
            |report, values| {
                report.host_environment = Some(values.clone());
                for key in values.keys() {
                    report
                        .environment
                        .insert(key.clone(), environment_text(&selected.environment, key)?);
                }
                Ok::<_, BuildFailure>(())
            },
        )?;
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

    // verus-boundary a3c9997cee5648af13824195ae5da288e89191716bc6c82b943be60cd9dd7064 Acquire owner records and pass both the source and operations through adopt_reuse.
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
        );
        let rows = adopt_reuse(
            &mut self.owner_source,
            reuse.map(|r| (r.source, r.operations)),
        )?;
        self.operations_with_reuse(&rows, stdout, stderr)
    }

    // verus-boundary 156bb2039490b32ee53c4bcc2083b0dd27908bdc0c227d705d4e3604e19efa03 Supply operation records and OS executable paths to selected_sdk, dispatch_operation, step_program and check_selected.
    fn operations_with_reuse(
        &mut self,
        reused: &BTreeMap<String, Operation>,
        stdout: &mut (impl Write + Send),
        stderr: &mut (impl Write + Send),
    ) -> Result<(), BuildFailure> {
        let selected = selected_sdk(self.selected.as_ref())?;
        execute_ordered(
            self.profile.operations.len(),
            &mut NativeSteps(|index: usize| {
                let name = &self.profile.operations[index];
                dispatch_operation(
                    &mut self.report,
                    reused.get(name),
                    || &self.operations[name],
                    |report, row| report.operations.push(row.clone()),
                    |report, method| {
                        let executable = step_program(
                            &method.tool,
                            selected.bindings.as_ref(),
                            |bindings| PathBuf::from(&bindings.cargo.path),
                            |bindings| PathBuf::from(&bindings.rustc.path),
                            || {
                                configured(
                                    self.root,
                                    &method.tool,
                                    &self.profile.tools,
                                    &selected.environment,
                                )
                            },
                        )?;
                        execute(
                            self.root,
                            &self.directory,
                            report,
                            method,
                            &executable,
                            &selected.environment,
                            stdout,
                            stderr,
                        )
                    },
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
    // verus-boundary 2572d2b50d27bf369b20aec3386ce6e6496f8a758f2e0f1eb83d7b57218a5221 Supply physical file checks, hashes and atomic persistence to install_source, keep_installed and replace_target.
    pub fn install_tool(&mut self, source: &Path, destination: &str) -> Result<(), BuildFailure> {
        let target = path(self.root, destination, b".chrono-harness/bin/")?;
        let (source, owner) = install_source(
            destination,
            &self.profile.participation.program,
            source,
            self.owner_source.as_deref(),
        );
        let keep = keep_installed(
            source.is_file(),
            owner,
            || format!("missing built tool: {}", source.display()),
            || {
                crate::owner::check_shared_install(
                    self.root,
                    &self.inherited,
                    &self.profile,
                    source,
                    &target,
                )
            },
            || {
                reuse_target(target.exists(), || {
                    Ok((file_identity(source)?.0, file_identity(&target)?.0))
                })
            },
        );
        replace_target(keep, || {
            let parent = target.parent().ok_or("missing install parent")?;
            fs::create_dir_all(parent).map_err(|error| error.to_string())?;
            let temporary =
                tempfile::NamedTempFile::new_in(parent).map_err(|error| error.to_string())?;
            fs::copy(source, temporary.path()).map_err(|error| error.to_string())?;
            temporary
                .persist(&target)
                .map_err(|error| error.to_string())?;
            Ok(())
        })?;
        self.report.installed.push(Installed {
            path: destination.into(),
            sha256: file_identity(&target)?.0,
        });
        Ok(())
    }

    /// 成功还须具备全部原操作、安装和 owner stage，调用方的 Ok 不能代替完成事实。
    // verus-boundary 86f0cc0435ae9e1cbdbd1293b94bb7a61abc11dadb01c9048f07014494b91fc7 Relativize the native path and pass the owner stage and its JSON encoder to store_stage.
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
        );
        store_stage(&mut self.report.owner_stage, stage, |value| {
            serde_json::to_value(value).map_err(|error| error.to_string())
        })?;
        Ok(())
    }

    // verus-boundary bf18ec5afad755a76af43543d859a4e13d0ad0b5398110aa0f61764b57aa0adf Serialize and sync native report bytes and apply retention callbacks through external_dependency, protect_report, publish_after_protection, publish_selected and publication_result.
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
                .filter(|path| external_dependency(directory.as_bytes(), path.as_bytes()))
                .map(str::to_owned)
                .collect();
            // Protect both generations and all explicitly reused originals before
            // releasing the producer or replacing the selected report bytes.
            let protected = protect_report(
                adopted,
                slot,
                |slot| self.inputs.reference(slot, directory, &dependencies),
                || self.inputs.dependencies(directory, &dependencies),
            );
            publish_after_protection(
                protected,
                &mut self.publication,
                |publication| {
                    let completion = publication
                        .complete(json!({"status":self.report.status,"error":self.report.error}));
                    completion_diagnostic(outcome.is_err(), completion, || {
                        self.inputs.diagnostic(directory).err()
                    })
                },
                || {
                    publish_selected(
                        slot,
                        adopted,
                        |_| {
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
                            Ok(())
                        },
                        |slot| self.inputs.settle(slot, directory),
                    )
                },
            )
        })();
        publication_result(outcome.as_ref().err(), publish, |error| {
            format!(
                "cannot publish bootstrap report {}: {error}",
                original.display()
            )
        })?;
        Ok(Published {
            original,
            report: self.report,
            outcome,
        })
    }
}
