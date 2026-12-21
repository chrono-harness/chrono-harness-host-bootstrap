//! 本宿主的 bootstrap 编排；原所有者继续负责租约、部署、报告保留和清理。
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    artifact_identity::equal_text, bootstrap_uses_local_owner, construction::BuildFailure,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{artifact_identity::equal_text, bootstrap_uses_local_owner};

#[cfg(verus_keep_ghost)]
use super::byte_prefix;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::byte_prefix;
use vstd::slice::slice_subrange;

verus! {
pub fn upgrade_schema(schema:&str) -> (out:Result<(),&'static str>)
    ensures out==if schema@=="chrono-bootstrap-owner-upgrade/v1"@ {Ok(())}
        else {Err("unsupported owner upgrade declaration")},
{
    if equal_text(schema,"chrono-bootstrap-owner-upgrade/v1") {Ok(())}
    else {Err("unsupported owner upgrade declaration")}
}

pub fn existing_report<T,E,R,V>(present:bool,read:R,validate:V) -> (out:Result<bool,E>)
    where R:FnOnce()->Result<(T,Option<(bool,bool)>),E>,V:FnOnce(T)->Result<(),E>,
    requires read.requires(()),forall|t:T| validate.requires((t,)),
    ensures if !present {out==Ok(false)} else {
        (out.is_err() && read.ensures((),Err::<(T,Option<(bool,bool)>),E>(out->Err_0))) ||
        exists|pair:(T,Option<(bool,bool)>)| #[trigger] read.ensures((),Ok::<(T,Option<(bool,bool)>),E>(pair))
            && if pair.1==Some((true,true)) {
                match out {
                    Ok(reuse)=>reuse && validate.ensures((pair.0,),Ok::<(),E>(())),
                    Err(e)=>validate.ensures((pair.0,),Err::<(),E>(e)),
                }
            } else {out==Ok(false)}
    },
{
    if !present {return Ok(false);}
    let pair=read()?;
    assert(read.ensures((),Ok::<(T,Option<(bool,bool)>),E>(pair)));
    match pair.1 {
        None=>Ok(false),
        Some((commit,tree))=>current_report(commit,tree,|| -> (r:Result<(),E>)
            ensures validate.ensures((pair.0,),r)
        {validate(pair.0)}),
    }
}

pub fn upgrade_unless_current<E,F:FnOnce()->Result<(),E>>(reuse:Result<bool,E>,construct:F)
    -> (out:Result<(),E>)
    requires construct.requires(()),
    ensures match reuse {
        Err(e)=>out==Err(e),
        Ok(true)=>out==Ok(()),
        Ok(false)=>construct.ensures((),out),
    },
{
    if reuse? {return Ok(());}
    construct()
}

pub fn final_line(bytes:&[u8]) -> (line:Option<&[u8]>)
    ensures match line {
        None=>forall|i:int| 0<=i<bytes.len() ==> bytes@[i]==10,
        Some(s)=>exists|start:int,end:int| 0<=start<end<=bytes.len()
            && s@==bytes@.subrange(start,end) && (start==0 || bytes@[start-1]==10)
            && (forall|i:int| start<=i<end ==> bytes@[i]!=10)
            && (forall|j:int| end<=j<bytes.len() ==> bytes@[j]==10),
    },
{
    let mut end=bytes.len();
    while end>0 && bytes[end-1]==10
        invariant end<=bytes.len(),forall|j:int| end<=j<bytes.len() ==> bytes@[j]==10,
        decreases end,
    {end-=1;}
    if end==0 {return None;}
    let mut start=end-1;
    while start>0 && bytes[start-1]!=10
        invariant start<end<=bytes.len(),forall|j:int| end<=j<bytes.len() ==> bytes@[j]==10,
            forall|i:int| start<=i<end ==> bytes@[i]!=10,
        decreases start,
    {start-=1;}
    Some(slice_subrange(bytes,start,end))
}

pub fn stage_payload(line:Option<&[u8]>) -> (out:Result<&[u8],&'static str>)
    ensures ({
        let prefix=b"chrono-owner-stage-result "@;
        match line {
            Some(s) if prefix.len()<=s.len() && (forall|i:int| 0<=i<prefix.len() ==> s@[i]==prefix[i])=>
                out.is_ok() && out->Ok_0@==s@.skip(prefix.len() as int),
            _=>out==Err("construction lacks its original stage result"),
        }
    }),
{
    let prefix=b"chrono-owner-stage-result ";
    if let Some(s)=line {
        if byte_prefix(s,prefix) {return Ok(slice_subrange(s,prefix.len(),s.len()));}
    }
    Err("construction lacks its original stage result")
}

pub fn announce_attempt<E,F:FnOnce()->Result<(),E>>(retained:bool,diagnostic:F) -> (out:Result<(),E>)
    requires diagnostic.requires(()),
    ensures if retained {diagnostic.ensures((),out)} else {out==Ok(())},
{
    if retained {diagnostic()} else {Ok(())}
}

pub fn close_attempt<P,C,D>(publication:Option<P>,outcome:Result<(),BuildFailure>,complete:C,diagnostic:D)
    -> (out:Result<(),BuildFailure>)
    where C:FnOnce(P,&'static str,&Result<(),BuildFailure>)->Result<(),String>,D:FnOnce()->Option<String>,
    requires forall|p:P,s:&'static str,o:&Result<(),BuildFailure>| complete.requires((p,s,o)),diagnostic.requires(()),
    ensures match publication {
        None=>out==outcome,
        Some(p)=>exists|done:Result<(),String>,s:&'static str| #[trigger] complete.ensures((p,s,&outcome),done) &&
            s==(if outcome.is_ok() {"completed"} else {"failed"}) &&
            (out.is_ok()==(outcome.is_ok() && done.is_ok())) &&
            (outcome.is_err() ==> out.is_err() && out->Err_0.exit_code==outcome->Err_0.exit_code) &&
            (outcome.is_ok() && done.is_err() ==> out.is_err() && out->Err_0.message==done->Err_0),
    },
{
    match publication {
        None=>outcome,
        Some(p)=>{
            let status=if outcome.is_ok() {"completed"} else {"failed"};
            let completion=complete(p,status,&outcome);
            finish_attempt(outcome,completion,diagnostic)
        }
    }
}

pub fn lifecycle_status<F:FnOnce()->String>(used:bool,failed:bool,describe:F) -> (out:Result<(),String>)
    requires describe.requires(()),
    ensures if used || failed {out==Ok(())} else {out.is_err() && describe.ensures((),out->Err_0)},
{
    if !used && !failed {return Err(describe());}
    Ok(())
}

pub fn decode_retained<T,F: FnOnce() -> Result<T,String>>(encoding: Option<&str>, decode: F)
    -> (out: Result<T,String>)
    requires decode.requires(()),
    ensures if encoding.is_some() && (encoding->Some_0@ == "chrono-retained-process/v1"@
        || encoding->Some_0@ == "chrono-retained-process/v2"@) { decode.ensures((),out) }
        else { out.is_err() && out->Err_0@ == "unsupported lifecycle process encoding"@ },
{
    if !supported_encoding(encoding) {
        return Err("unsupported lifecycle process encoding".to_string());
    }
    decode()
}

pub fn owner_program<T,E,F: FnOnce() -> Result<T,E>>(
    primary: bool, local: T, probe: Result<(),(bool,E)>, coordinator: F,
) -> (out: Result<T,E>)
    requires coordinator.requires(()),
    ensures match probe {
        Err((false,e)) => out == Err(e),
        Err((true,_)) => if primary { out == Ok(local) } else { coordinator.ensures((),out) },
        Ok(()) => out == Ok(local),
    },
{
    let present = match probe {
        Ok(()) => true,
        Err((true,_)) => false,
        Err((false,error)) => return Err(error),
    };
    if bootstrap_uses_local_owner(primary, present) { Ok(local) } else { coordinator() }
}

pub fn owner_participation<F: FnOnce() -> Result<bool,BuildFailure>>(
    enabled: Result<bool,BuildFailure>, execute: F,
) -> (out: Result<bool,BuildFailure>)
    requires execute.requires(()),
    ensures if enabled == Ok(true) { execute.ensures((),out) } else { out == enabled },
{
    if !enabled? { return Ok(false); }
    execute()
}

pub fn managed_result<T, F: FnOnce(T) -> Result<(),BuildFailure>>(
    managed: Option<T>, observe: F,
) -> (out: Result<(),BuildFailure>)
    requires forall|t:T| observe.requires((t,)),
    ensures match managed {
        None => out == Ok(()),
        Some(t) => observe.ensures((t,),out),
    },
{
    match managed { None => Ok(()), Some(process) => observe(process) }
}

pub fn phase_report<T,E,F: FnOnce() -> Result<(),String>,D: FnOnce(E) -> String>(
    decoded: Result<T,E>, exit: Option<i32>, forward: F, detail: D,
) -> (out: Result<T,BuildFailure>)
    requires forward.requires(()), forall|e:E| detail.requires((e,)),
    ensures match decoded {
        Ok(report) => out == Ok(report),
        Err(e) => out.is_err() && (
            (out->Err_0.exit_code == None && forward.ensures((),Err::<(),String>(out->Err_0.message))) ||
            (forward.ensures((),Ok::<(),String>(())) &&
                out->Err_0.exit_code == (if exit == Some(0i32) { None } else { exit })
                && detail.ensures((e,),out->Err_0.message))
        ),
    },
{
    match decoded {
        Ok(report) => Ok(report),
        Err(error) => {
            forward()?;
            let code = if exit == Some(0) { None } else { exit };
            Err(BuildFailure { message: detail(error), exit_code: code })
        }
    }
}

pub fn record_consumer<P,W,A>(valid: bool, publication: Option<P>, write: W, accept: A)
    -> (out: Result<(),String>)
    where W: FnOnce() -> Result<(),String>, A: FnOnce(P) -> Result<(),String>,
    requires write.requires(()), forall|p:P| accept.requires((p,)),
    ensures if !valid {
        out.is_err() && out->Err_0@ == "owner phase report consumer differs from the original"@
    } else {
        (out.is_err() && write.ensures((),out)) ||
        (write.ensures((),Ok::<(),String>(())) && match publication {
            None => out == Ok(()),
            Some(p) => accept.ensures((p,),out),
        })
    },
{
    if !valid { return Err("owner phase report consumer differs from the original".to_string()); }
    write()?;
    if let Some(p) = publication { accept(p)?; }
    Ok(())
}

pub fn current_adoption<T>(observed:Result<Option<T>,String>) -> (out:Result<(),String>)
    ensures match observed {
        Err(e)=>out==Err(e),Ok(Some(_))=>out==Ok(()),
        Ok(None)=>out.is_err() && out->Err_0@=="owner deployment did not publish current adoption"@,
    },
{
    match observed? {
        Some(_)=>Ok(()),
        None=>Err("owner deployment did not publish current adoption".to_string()),
    }
}


pub fn wrapper_outcome<T,F:FnOnce()->String>(process:Result<T,BuildFailure>,success:bool,exit:Option<i32>,message:F)
    -> (out:Result<T,BuildFailure>)
    requires message.requires(()),
    ensures if process.is_err() || success {out==process}
        else {out.is_err() && out->Err_0.exit_code==exit && message.ensures((),out->Err_0.message)},
{
    let value=process?;
    if !success {return Err(BuildFailure{message:message(),exit_code:exit});}
    Ok(value)
}

pub fn launch_owner<F:FnOnce()->bool,G:FnOnce()->bool,U:FnOnce()->Result<(),BuildFailure>>(
    coordinator:bool,git_directory:F,program_exists:G,upgrade:bool,run:U)
    -> (out:Result<bool,BuildFailure>)
    requires git_directory.requires(()),program_exists.requires(()),run.requires(()),
    ensures if !coordinator {out==Ok(true)} else {
        (git_directory.ensures((),true) && program_exists.ensures((),false) && out==Ok(false))
        || ((git_directory.ensures((),false) || program_exists.ensures((),true)) && (
            if !upgrade {out==Ok(true)} else {match out {
                Ok(launch)=>launch && run.ensures((),Ok::<(),BuildFailure>(())),
                Err(e)=>run.ensures((),Err::<(),BuildFailure>(e)),
            }}
        ))
    },
{
    if coordinator {
        if git_directory() && !program_exists() {return Ok(false);}
        if upgrade {run()?;}
    }
    Ok(true)
}

pub fn finish_attempt<D:FnOnce()->Option<String>>(outcome:Result<(),BuildFailure>,completion:Result<(),String>,diagnostic:D)
    -> (out:Result<(),BuildFailure>)
    requires diagnostic.requires(()),
    ensures completion.is_ok() && outcome.is_ok() ==> out==outcome,
        (completion.is_err() || outcome.is_err()) ==> out.is_err() && match outcome {
            Ok(())=>out->Err_0.exit_code.is_none() && out->Err_0.message==completion->Err_0,
            Err(primary)=>out->Err_0.exit_code==primary.exit_code &&
                if completion.is_err() {out->Err_0.message@==primary.message@+"; owner attempt retention: "@+completion->Err_0@}
                else {(diagnostic.ensures((),None::<String>) && out==outcome) ||
                    exists|e:String| #[trigger] diagnostic.ensures((),Some(e)) &&
                        out->Err_0.message@==primary.message@+"; owner attempt retention: "@+e@},
        },
{
    if outcome.is_ok() && completion.is_ok() {return outcome;}
    let diag=diagnostic();
    let error=match completion {
        Err(e)=>e,
        Ok(())=>match diag {None=>return outcome,Some(e)=>{
            assert(diagnostic.ensures((),Some(e)));
            e
        }},
    };
    match outcome {
        Ok(())=>Err(BuildFailure{exit_code:None,message:error}),
        Err(mut primary)=>{
            primary.message.push_str("; owner attempt retention: ");
            primary.message.push_str(error.as_str());
            Err(primary)
        },
    }
}


pub fn upgrade_path<A,E,P,C>(adopted:Result<Option<A>,E>,published:P,current:C)
    -> (out:Result<bool,E>)
    where P:FnOnce(A)->Result<(),E>, C:FnOnce()->Result<bool,E>,
    requires forall|a:A| published.requires((a,)),current.requires(()),
    ensures match adopted {
        Err(e)=>out==Err(e),
        Ok(None)=>current.ensures((),out),
        Ok(Some(a))=>match out {
            Err(e)=>published.ensures((a,),Err::<(),E>(e)),
            Ok(reuse)=>reuse && published.ensures((a,),Ok::<(),E>(())),
        },
    },
{
    match adopted? {
        Some(a)=>{published(a)?;Ok(true)},
        None=>current(),
    }
}

pub fn current_report<E,V:FnOnce()->Result<(),E>>(same_commit:bool,same_tree:bool,validate:V)
    -> (out:Result<bool,E>)
    requires validate.requires(()),
    ensures if !same_commit || !same_tree {out==Ok(false)} else {match out {
        Err(e)=>validate.ensures((),Err::<(),E>(e)),
        Ok(reuse)=>reuse && validate.ensures((),Ok::<(),E>(())),
    }},
{
    if !same_commit || !same_tree {return Ok(false);}
    validate()?;
    Ok(true)
}

pub fn owner_transaction<T,E,M,C,D,A>(migrate:M,construct:C,deploy:D,adopt:A)
    -> (out:Result<(),E>)
    where M:FnOnce()->Result<(),E>,C:FnOnce()->Result<T,E>,D:FnOnce(T)->Result<(),E>,A:FnOnce()->Result<(),E>,
    requires migrate.requires(()),construct.requires(()),forall|t:T| deploy.requires((t,)),adopt.requires(()),
    ensures (out.is_err() && migrate.ensures((),out))
        || (migrate.ensures((),Ok::<(),E>(())) && (
            (out.is_err() && construct.ensures((),Err::<T,E>(out->Err_0))) ||
            exists|stage:T| #[trigger] construct.ensures((),Ok::<T,E>(stage)) && (
                (out.is_err() && deploy.ensures((stage,),out)) ||
                (deploy.ensures((stage,),Ok::<(),E>(())) && adopt.ensures((),out))
            )
        )),
{
    migrate()?;
    let stage=construct()?;
    assert(construct.ensures((),Ok::<T,E>(stage)));
    deploy(stage)?;
    adopt()
}

pub fn recheck_owner<F: FnOnce() -> Result<bool,String>>(matched: bool, read: F)
    -> (out: Result<(),String>)
    requires read.requires(()),
    ensures if !matched {
        out.is_err() && out->Err_0@ == "qualified selected owner changed before construction"@
    } else {
        (out.is_err() && read.ensures((),Err::<bool,String>(out->Err_0))) ||
        (out.is_ok() && read.ensures((),Ok::<bool,String>(true))) ||
        (out.is_err() && out->Err_0@ == "qualified selected owner changed before construction"@
            && read.ensures((),Ok::<bool,String>(false)))
    },
{
    if !matched || !read()? {
        return Err("qualified selected owner changed before construction".to_string());
    }
    Ok(())
}

pub fn upgrade_ready(dirty:Option<bool>,error:bool) -> (out:Result<(),&'static str>)
    ensures out==if dirty==Some(false) && !error {Ok(())}
        else {Err("owner upgrade requires clean committed candidate source")},
{
    if dirty!=Some(false) || error {return Err("owner upgrade requires clean committed candidate source");}
    Ok(())
}

pub fn gate_marker<E,C:FnOnce()->Result<(),E>,F:FnOnce()->E>(marker:Option<bool>,upgrade:bool,stage:bool,capabilities:C,mismatch:F)
    -> (out:Result<bool,E>)
    requires capabilities.requires(()),mismatch.requires(()),
    ensures match marker {
        None=>out==Ok(true),
        Some(false)=>out.is_err() && mismatch.ensures((),out->Err_0),
        Some(true)=>if upgrade || stage {match out {
            Ok(launch)=> !launch && capabilities.ensures((),Ok::<(),E>(())),
            Err(e)=>capabilities.ensures((),Err::<(),E>(e)),
        }} else {out==Ok(false)},
    },
{
    match marker {
        None=>Ok(true),
        Some(false)=>Err(mismatch()),
        Some(true)=>{
            if upgrade || stage {capabilities()?;}
            Ok(false)
        },
    }
}


pub fn supported_encoding(encoding: Option<&str>) -> (allowed: bool)
    ensures allowed == match encoding {
        Some(s) => s@ == "chrono-retained-process/v1"@ || s@ == "chrono-retained-process/v2"@,
        None => false,
    },
{
    match encoding {
        Some(s) => equal_text(s, "chrono-retained-process/v1")
            || equal_text(s, "chrono-retained-process/v2"),
        None => false,
    }
}

pub fn owner_original(schema: Option<&str>, consumer: Option<&str>, expected: &str,
    report: Option<&str>, count: usize, original: Option<&str>) -> (accepted: bool)
    ensures accepted == match (schema, consumer, report, original) {
        (Some(s), Some(c), Some(path), Some(source)) =>
            s@ == "chrono-retention-consumer/v1"@ && c@ == expected@
            && count == 1 && path@ == source@,
        _ => false,
    },
{
    match (schema, consumer, report, original) {
        (Some(s), Some(c), Some(path), Some(source)) =>
            equal_text(s, "chrono-retention-consumer/v1") && equal_text(c, expected)
            && count == 1 && equal_text(path, source),
        _ => false,
    }
}

/// Even a zero exit code is a failure if the producer recorded a failure.
pub fn process_outcome<F: FnOnce() -> String>(failed: bool, code: i32, message: F)
    -> (result: Result<(), BuildFailure>)
    requires message.requires(()),
    ensures result.is_ok() == (!failed && code == 0),
        result.is_err() ==> result.unwrap_err().exit_code == Some(code)
            && message.ensures((), result.unwrap_err().message),
{
    if failed || code != 0 {
        Err(BuildFailure { message: message(), exit_code: Some(code) })
    } else { Ok(()) }
}

pub fn write_destination<P, E, F: FnOnce(P) -> Result<(), E>, G: FnOnce() -> Result<(), E>>(
    publication: Option<P>, retained: F, direct: G,
) -> (result: Result<(), E>)
    requires publication.is_some() ==> retained.requires((publication.unwrap(),)),
        direct.requires(()),
    ensures match publication {
        Some(p) => retained.ensures((p,), result),
        None => direct.ensures((), result),
    },
{
    match publication {
        Some(p) => retained(p),
        None => direct(),
    }
}

pub fn qualified_copy_matches(original_digest: bool, executable_digest: bool, length: u64, expected: u64)
    -> (matches: bool)
    ensures matches == (original_digest && executable_digest && length == expected),
{
    original_digest && executable_digest && length == expected
}
}

#[cfg(not(verus_keep_ghost))]
use crate::files::{file_identity, sha256};
#[cfg(not(verus_keep_ghost))]
use crate::{
    bindings::{self, Environment, NativePlatform},
    construction::BuildFailure,
    original, owner,
    profile::{self, Profile},
    source,
};
#[cfg(not(verus_keep_ghost))]
use crate::{
    codec::{ProcessResult, decode, json},
    retention::{self, Publication},
};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{ffi::OsStr, fs, io::Write, os::unix::fs::PermissionsExt, path::Path};

#[cfg(not(verus_keep_ghost))]
// verus-boundary c0b4de604e090fbc9ece6eee30b772d49cb046645becad06b383c968b72cf2f4 Open the attempt output with create_new and write the original bytes.
fn write_new(path: &Path, bytes: &[u8]) -> Result<(), String> {
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .and_then(|mut stream| stream.write_all(bytes))
        .map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8942d7dcccbc18c834be73d442ebeb7065c0166201cf8ea32fd32e78bfecce23 Supply publication and create_new file writers to write_destination.
fn write_attempt(
    publication: Option<&Publication>,
    path: &Path,
    bytes: &[u8],
) -> Result<(), String> {
    write_destination(
        publication,
        |p| p.write_file(path, bytes),
        || write_new(path, bytes),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 38e170ca575aa67bca093844b66b98c53922a113b1d6b3a5ecc9a8e7b5402bcf Pass the JSON encoding and stream decoder to decode_retained.
fn retained_process(value: &Value) -> Result<ProcessResult, String> {
    decode_retained(value["encoding"].as_str(), || {
        crate::codec::expanded_process(value)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ae931d04061c7e610bf3ef321f774ddd59aba5d186f4e1afa9a08e1f9084496c Pass stdout and stderr byte writes to write_pair.
fn forward(process: &ProcessResult) -> Result<(), String> {
    crate::execution::write_pair(std::io::stdout().write_all(&process.stdout_bytes), || {
        std::io::stderr().write_all(&process.stderr_bytes)
    })
    .map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7188bd3c1c0b6b9aadba778e3b4ce0f48c997d542db564972c107370babe9004 Bind command output, retention writes and JSON consumer fields to phase_report, record_consumer, managed_result and wrapper_outcome.
pub fn run_owner(
    root: &Path,
    environment: &Environment,
    program: &Path,
    arguments: &[&str],
    directory: &Path,
    name: &str,
    publication: Option<&Publication>,
) -> Result<Value, BuildFailure> {
    let consumer = format!(
        "bootstrap-owner:{}:{name}",
        directory
            .file_name()
            .and_then(OsStr::to_str)
            .ok_or("invalid owner attempt")?
    );
    let mut command = bindings::command(root, program, arguments, environment)?;
    let output = command
        .args(["--report-consumer", &consumer])
        .output()
        .map_err(|error| error.to_string())?;
    write_attempt(
        publication,
        &directory.join(format!("{name}.stdout")),
        &output.stdout,
    )?;
    write_attempt(
        publication,
        &directory.join(format!("{name}.stderr")),
        &output.stderr,
    )?;
    use std::os::unix::process::ExitStatusExt;
    let exit = crate::verified_bindings::process_exit(output.status.code(), output.status.signal());
    write_attempt(
        publication,
        &directory.join(format!("{name}.exit")),
        format!("{}\n", exit.unwrap_or(1)).as_bytes(),
    )?;
    std::io::stderr()
        .write_all(&output.stderr)
        .map_err(|error| error.to_string())?;
    let report = phase_report(
        json(&output.stdout),
        exit,
        || {
            std::io::stdout()
                .write_all(&output.stdout)
                .map_err(|error| error.to_string())
        },
        |error| format!("owner phase has no original JSON report: {error}"),
    )?;
    let declaration = &report["report_consumer"];
    let originals = declaration["originals"]
        .as_array()
        .ok_or("owner phase report consumer originals are missing")?;
    let valid = owner_original(
        declaration["schema"].as_str(),
        declaration["consumer"].as_str(),
        &consumer,
        report["report_path"].as_str(),
        originals.len(),
        originals.first().and_then(|entry| entry["path"].as_str()),
    );
    record_consumer(
        valid,
        publication,
        || {
            write_attempt(
                publication,
                &directory.join(format!("{name}-consumer.json")),
                &serde_json::to_vec(declaration).map_err(|error| error.to_string())?,
            )
        },
        |active| active.accept_consumer(declaration),
    )?;
    let process = managed_result(report.get("managed_process"), |value| {
        let process = retained_process(value)?;
        forward(&process)?;
        process_outcome(process.failure.is_some(), process.exit_code, || {
            format!("bootstrap process failed: {:?}", process.failure)
        })
    });
    wrapper_outcome(process, output.status.success(), exit, || {
        format!("owner phase failed: {}", output.status)
    })?;
    Ok(report)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Upgrade {
    schema: String,
    selected_original: String,
    stage_config: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a874e3c7facf34b70890a5e1eaafcb9bade4e803b28f5dd9b616214cd566b859 Read configuration and Git observations, supply owner and filesystem operations to verified reuse, transaction and completion decisions, and decode the selected stage payload.
pub fn upgrade(
    root: &Path,
    config: &str,
    profile: &Profile,
    native: &NativePlatform,
    environment: &Environment,
) -> Result<(), BuildFailure> {
    let declaration: Upgrade = decode(&profile::read(
        root,
        profile
            .owner_upgrade
            .as_ref()
            .ok_or("owner upgrade is missing")?,
        b".chrono-harness/ci/",
    )?)?;
    upgrade_schema(&declaration.schema)?;
    profile::path(
        root,
        &declaration.selected_original,
        b".chrono-harness/state/",
    )?;
    profile::path(root, &declaration.stage_config, b".chrono-harness/ci/")?;
    let observed = source::observe(root, environment);
    upgrade_ready(observed.dirty, observed.error.is_some())?;
    let selected = profile::path(
        root,
        &profile.participation.program,
        b".chrono-harness/bin/",
    )?;
    let reuse = upgrade_path(
        owner::adopted_owner(
            root,
            environment,
            &profile.participation.program,
            true,
            observed.commit.as_deref(),
        ),
        |adoption| {
            owner::qualified_publication(
                root,
                environment,
                native,
                &adoption,
                &profile.participation.program,
                &declaration.selected_original,
            )
            .map(|_| ())
        },
        || {
            let original = profile.report_destination(root)?;
            existing_report(
                original.exists(),
                || {
                    let raw = fs::read(original).map_err(|error| error.to_string())?;
                    let report: crate::construction::Report = decode(&raw)?;
                    let identity = report
                        .source
                        .as_ref()
                        .map(|id| (id.commit == observed.commit, id.tree == observed.tree));
                    Ok((raw, identity))
                },
                |raw| {
                    original::Producer::read(config, native, &|path| {
                        profile::read(root, path, b".chrono-harness/")
                    })?
                    .validate(&raw, &observed, &|path| {
                        profile::read(root, path, b".chrono-harness/state/")
                    })
                    .map(|_| ())
                },
            )
        },
    );
    upgrade_unless_current(reuse.map_err(BuildFailure::from), || {
        let qualification = owner::qualified_selected_original(
            root,
            environment,
            native,
            &declaration.selected_original,
            &profile.participation.program,
        )?;
        let original = profile::read_original(
            root,
            &qualification.path,
            b".chrono-harness/state/",
            qualification.report_slot.as_deref(),
        )?;
        let bytes = fs::read(&selected).map_err(|error| error.to_string())?;
        recheck_owner(
            qualified_copy_matches(
                sha256(&original) == qualification.sha256,
                sha256(&bytes) == qualification.selected.sha256,
                bytes.len() as u64,
                qualification.selected.size,
            ),
            || Ok(owner::file_binding(&selected)? == qualification.selected),
        )?;
        let parent = profile::path(
            root,
            ".chrono-harness/state/bootstrap-owner-upgrade",
            b".chrono-harness/state/",
        )?;
        fs::create_dir_all(&parent).map_err(|error| error.to_string())?;
        let scope = retention::scope(root)?;
        let (directory, publication) = scope.create(
            root,
            &parent,
            "attempt-",
            "check-original",
            serde_json::json!({"status":"started","completion":"not-established"}),
        )?;
        let relative = directory
            .strip_prefix(root)
            .map_err(|error| error.to_string())?
            .to_str()
            .ok_or("non UTF-8 owner attempt")?;
        announce_attempt(publication.is_some(), || scope.diagnostic(relative))?;
        let outcome = (|| -> Result<(), BuildFailure> {
            write_attempt(
                publication.as_ref(),
                &directory.join("selected-producer.json"),
                &original,
            )?;
            write_attempt(
                publication.as_ref(),
                &directory.join("selected-qualification.json"),
                &serde_json::to_vec(&qualification).map_err(|error| error.to_string())?,
            )?;
            let carrier = directory.join("construction-owner");
            write_attempt(publication.as_ref(), &carrier, &bytes)?;
            fs::set_permissions(&carrier, fs::Permissions::from_mode(0o755))
                .map_err(|error| error.to_string())?;
            recheck_owner(
                owner::file_binding(&selected)? == qualification.selected,
                || Ok(file_identity(&carrier)?.0 == qualification.selected.sha256),
            )?;
            write_attempt(
                publication.as_ref(),
                &directory.join("upgrade.json"),
                &profile::read(
                    root,
                    profile.owner_upgrade.as_ref().unwrap(),
                    b".chrono-harness/ci/",
                )?,
            )?;
            let host = root.to_str().ok_or("non UTF-8 host root")?;
            let common = [
                "--host-root",
                host,
                "--config",
                profile.participation.config.as_str(),
            ];
            owner_transaction(
                || {
                    run_owner(
                        root,
                        environment,
                        &carrier,
                        &[
                            "migrate", common[0], common[1], common[2], common[3], "--path", host,
                        ],
                        &directory,
                        "migration",
                        publication.as_ref(),
                    )
                    .map(|_| ())
                },
                || {
                    let built = run_owner(
                        root,
                        environment,
                        &carrier,
                        &[
                            "bootstrap",
                            common[0],
                            common[1],
                            common[2],
                            common[3],
                            "--bootstrap-config",
                            &declaration.stage_config,
                        ],
                        &directory,
                        "construction",
                        publication.as_ref(),
                    )?;
                    let process = retained_process(&built["managed_process"])?;
                    let descriptor: owner::Reference =
                        decode(stage_payload(final_line(&process.stdout_bytes))?)?;
                    let qualified = owner::stage_report(
                        root,
                        environment,
                        native,
                        &descriptor.path,
                        Some(&descriptor.sha256),
                        None,
                        None,
                    )?;
                    let staged = profile::path(
                        root,
                        &qualified.stage.staged.path,
                        owner::STAGES.as_bytes(),
                    )?;
                    Ok((staged, descriptor))
                },
                |(staged, descriptor)| {
                    run_owner(
                        root,
                        environment,
                        &staged,
                        &[
                            "deploy-owner",
                            common[0],
                            common[1],
                            common[2],
                            common[3],
                            "--bootstrap-config",
                            &declaration.stage_config,
                            "--stage-result",
                            &descriptor.path,
                            "--stage-sha256",
                            &descriptor.sha256,
                        ],
                        &directory,
                        "deployment",
                        publication.as_ref(),
                    )
                    .map(|_| ())
                },
                || {
                    current_adoption(owner::adopted_owner(
                        root,
                        environment,
                        &profile.participation.program,
                        true,
                        observed.commit.as_deref(),
                    ))?;
                    Ok(())
                },
            )
        })();
        close_attempt(
            publication,
            outcome,
            |publication, status, outcome| {
                publication.complete(serde_json::json!({
                    "status":status,
                    "error":outcome.as_ref().err().map(|error| &error.message),
                    "exit_code":outcome.as_ref().err().and_then(|error| error.exit_code),
                }))
            },
            || scope.diagnostic(relative).err(),
        )
    })
}

/// 返回 true 表示实际生命周期子进程已经完成本次 bootstrap。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2e48bd5a8272f9154fca59d2cfc1df0018498970ca7ba6e89b16aa6239cc1b6d Supply native Git, owner path and child observations to gate_marker, owner_program, launch_owner and owner_participation.
pub fn participate(
    root: &Path,
    config: &str,
    profile: &Profile,
    native: &NativePlatform,
    environment: &Environment,
) -> Result<bool, BuildFailure> {
    let enabled = gate_marker(
        environment
            .get(OsStr::new("CHRONO_WORKTREE_BOOTSTRAP"))
            .map(|marker| Path::new(marker) == root),
        profile.owner_upgrade.is_some(),
        profile.owner_stage.is_some(),
        || owner::require_capabilities(root, environment),
        || "bootstrap participation root mismatch".to_string(),
    )
    .map_err(BuildFailure::from);
    owner_participation(enabled, || {
        let anchor = owner::coordinator_root(root, profile, environment)?;
        let local = profile::path(
            root,
            &profile.participation.program,
            b".chrono-harness/bin/",
        )?;
        let probe = fs::symlink_metadata(&local).map(|_| ()).map_err(|error| {
            (
                error.kind() == std::io::ErrorKind::NotFound,
                error.to_string(),
            )
        });
        let program = owner_program(anchor == root, local, probe, || {
            profile::path(
                &anchor,
                &profile.participation.program,
                b".chrono-harness/bin/",
            )
        })?;
        let launch = launch_owner(
            anchor == root,
            || root.join(".git").is_dir(),
            || program.exists(),
            profile.owner_upgrade.is_some(),
            || upgrade(root, config, profile, native, environment),
        );
        owner_participation(launch, || {
            let output = bindings::command(
                root,
                &program,
                &[
                    "bootstrap",
                    "--host-root",
                    root.to_str().ok_or("non UTF-8 host root")?,
                    "--config",
                    &profile.participation.config,
                    "--bootstrap-config",
                    config,
                ],
                environment,
            )?
            .output()
            .map_err(|error| error.to_string())?;
            let report = json(&output.stdout).map_err(|error| {
                format!(
                    "bootstrap ownership refused: {error}: {} {}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                )
            })?;
            let process = retained_process(&report["managed_process"])?;
            forward(&process)?;
            std::io::stderr()
                .write_all(&output.stderr)
                .map_err(|error| error.to_string())?;
            eprintln!(
                "bootstrap ownership original report: {}",
                anchor
                    .join(
                        report["report_path"]
                            .as_str()
                            .ok_or("bootstrap ownership original path is missing")?
                    )
                    .display()
            );
            lifecycle_status(
                report["status"] == "used",
                report["managed_command_failed"] == true,
                || format!("bootstrap lifecycle failed: {}", report["error"]),
            )?;
            wrapper_outcome(
                process_outcome(process.failure.is_some(), process.exit_code, || {
                    format!("bootstrap process failed: {:?}", process.failure)
                }),
                output.status.success(),
                None,
                || "bootstrap lifecycle wrapper failed".to_string(),
            )?;
            Ok(true)
        })
    })
}
