//! Execution and collection of one host-declared Verus proof in a fresh check directory.
#[cfg(verus_keep_ghost)]
use super::{
    artifact_identity::equal_text, ascii_component, original::operation_record_matches,
    same_name_list, stream_matches, valid_ascii_component,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity::equal_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{stream_matches, valid_ascii_component};
use vstd::prelude::*;

verus! {
/// The first source is the crate root. Keep the complete source list for collection.
pub fn proof_root<T>(sources:&[T]) -> (out:Result<&T,&'static str>)
    ensures if sources.len()==0 { out == Err("E_VERUS_COVERAGE: missing proof root") }
        else { out == Ok(&sources@[0]) },
{
    if sources.is_empty() { Err("E_VERUS_COVERAGE: missing proof root") } else { Ok(&sources[0]) }
}

pub fn publish_proof<T,E,W:FnOnce(T)->Result<(),E>>(result:Result<T,E>,write:W)
    -> (out:Result<(),E>)
    requires forall|t:T| write.requires((t,)),
    ensures match result { Err(e) => out == Err(e), Ok(t) => write.ensures((t,),out) },
{
    let original=result?;
    write(original)
}

/// Both running and collecting reconstruct this exact strict invocation.
pub fn proof_arguments(source:&str,output:&str) -> (args:Vec<String>)
    ensures args.len()==12,
        args@[0]@ == "--crate-type=lib"@,
        args@[1]@ == "--no-cheating"@,
        args@[2]@ == "--no-external-by-default"@,
        args@[3]@ == "--num-threads"@,
        args@[4]@ == "2"@,
        args@[5]@ == "--output-json"@,
        args@[6]@ == "--compile"@,
        args@[7]@ == "--emit=link="@ + output@ + ",dep-info="@ + output@ + ".d"@,
        args@[8]@ == source@,
        args@[9]@ == "-o"@,
        args@[10]@ == output@,
        args@[11]@ == "-Zchecksum-hash-algorithm=sha256"@,
{
    let mut emit="--emit=link=".to_string();
    emit.push_str(output);
    emit.push_str(",dep-info=");
    emit.push_str(output);
    emit.push_str(".d");
    vec!["--crate-type=lib".to_string(),"--no-cheating".to_string(),"--no-external-by-default".to_string(),
        "--num-threads".to_string(),"2".to_string(),"--output-json".to_string(),"--compile".to_string(),
        emit,source.to_string(),"-o".to_string(),output.to_string(),"-Zchecksum-hash-algorithm=sha256".to_string()]
}

/// Both collectors require the process produced by this operation.
pub fn original_for(recorded: &str, operation: &str, reused: bool) -> (original: bool)
    ensures original == (recorded@ == operation@ && !reused),
{
    !reused && equal_text(recorded, operation)
}
/// Only successful runs can create a receipt. A failed diagnostic copy is itself an error.
pub fn finish<P,E,F,W>(process:P, exit:i32, forward:F, publish:W, failure:E) -> (out:Result<(),E>)
    where F:FnOnce(P)->Result<(),E>, W:FnOnce(P)->Result<(),E>,
    requires forward.requires((process,)), publish.requires((process,)),
    ensures if exit == 0 { publish.ensures((process,),out) }
        else { out.is_err() && (forward.ensures((process,),out)
            || (out == Err(failure) && forward.ensures((process,),Ok::<(),E>(()))) ) },
{
    if exit == 0 { return publish(process); }
    forward(process)?;
    Err(failure)
}

pub fn prepare<T,F:FnOnce()->Result<(T,bool),String>>(operation:&[u8], locate:F) -> (out:Result<T,String>)
    requires locate.requires(()),
    ensures if !ascii_component(operation@) {
        out.is_err() && out->Err_0@ == "invalid proof operation name"@
    } else {
        (out.is_err() && locate.ensures((),Err::<(T,bool),String>(out->Err_0))) ||
        exists|t:T, inside:bool| #[trigger] locate.ensures((),Ok::<(T,bool),String>((t,inside))) &&
            if inside { out == Ok(t) } else { out.is_err() && out->Err_0@ == "proof scratch is outside the host"@ }
    },
{
    if !valid_ascii_component(operation) { return Err("invalid proof operation name".to_string()); }
    let (paths,inside) = locate()?;
    if !inside { return Err("proof scratch is outside the host".to_string()); }
    Ok(paths)
}

pub fn invocation<V:FnOnce()->Result<String,String>>(
    recorded:&str, operation:&str, reused:bool, tool:&str, wanted:&str,
    argv:&Vec<String>, expected:&Vec<String>, cwd:&str, root:Option<&str>, pid:u32, exit:i32,
    verifier:&str, observe:V, stdout:bool, stderr:bool,
) -> (out:Result<bool,String>)
    requires observe.requires(()),
    ensures
        if recorded@ != operation@ || reused { out == Ok(false) }
        else if root.is_none() { out.is_err() && out->Err_0@ == "non UTF-8 root"@ }
        else if tool@ != wanted@ || !same_name_list(argv@,expected@) || cwd@ != root.unwrap()@
                || pid == 0 || exit != 0 { out == Ok(false) }
        else {
            (out.is_err() && observe.ensures((),Err::<String,String>(out->Err_0))) ||
            exists|hash:String| #[trigger] observe.ensures((),Ok::<String,String>(hash)) &&
                out == Ok(verifier@ == hash@ && stdout && stderr)
        },
{
    if !original_for(recorded,operation,reused) { return Ok(false); }
    let root = match root { Some(s) => s, None => return Err("non UTF-8 root".to_string()) };
    if !operation_record_matches(tool,wanted,argv,expected,cwd,root,pid,exit) { return Ok(false); }
    Ok(equal_text(verifier,observe()?.as_str()) && stdout && stderr)
}

#[verifier::prophetic]
pub open spec fn observed<F:FnOnce()->Result<(String,u64),String>>(read:F, hash:Seq<char>, size:u64) -> bool {
    exists|s:String| #[trigger] read.ensures((),Ok::<(String,u64),String>((s,size))) && s@ == hash
}

fn confirm<F:FnOnce()->Result<(String,u64),String>>(read:F, hash:&str, size:u64) -> (out:Result<bool,String>)
    requires read.requires(()),
    ensures
        out == Ok(true) ==> observed(read,hash@,size),
        out == Ok(false) ==> exists|pair:(String,u64)| #[trigger] read.ensures((),Ok::<(String,u64),String>(pair))
            && (pair.0@ != hash@ || pair.1 != size),
        out.is_err() ==> read.ensures((),Err::<(String,u64),String>(out->Err_0)),
{
    let (digest,len) = read()?;
    Ok(stream_matches(digest.as_str(),hash,len,size))
}

pub fn collect_original<L,D,S,R,H>(valid:bool,
    library:(String,u64), lib:L, dependency:(String,u64), dep:D,
    stderr:(String,u64), errors:S, stdout:(String,u64), report:R, digest:H,
    rejected:String, changed:String) -> (out:Result<String,String>)
    where L:FnOnce()->Result<(String,u64),String>, D:FnOnce()->Result<(String,u64),String>,
        S:FnOnce()->Result<(String,u64),String>, R:FnOnce()->Result<String,String>, H:FnOnce(&[u8])->String,
    requires lib.requires(()), dep.requires(()), errors.requires(()), report.requires(()),
        forall|bytes:&[u8]| digest.requires((bytes,)),
    ensures
        !valid ==> out == Err(rejected),
        out.is_ok() ==> valid && observed(lib,library.0@,library.1)
            && observed(dep,dependency.0@,dependency.1)
            && observed(errors,stderr.0@,stderr.1)
            && report.ensures((),out) && vstd::utf8::encode_utf8(out->Ok_0@).len() == stdout.1
            && exists|hash:String, bytes:&[u8]| #[trigger] digest.ensures((bytes,),hash) && hash@ == stdout.0@
                && bytes@ == vstd::utf8::encode_utf8(out->Ok_0@),
        out.is_err() ==> out == Err(rejected) || out == Err(changed) || report.ensures((),out)
            || lib.ensures((),Err::<(String,u64),String>(out->Err_0))
            || dep.ensures((),Err::<(String,u64),String>(out->Err_0))
            || errors.ensures((),Err::<(String,u64),String>(out->Err_0)),
{
    if !valid || !confirm(lib,library.0.as_str(),library.1)?
        || !confirm(dep,dependency.0.as_str(),dependency.1)?
        || !confirm(errors,stderr.0.as_str(),stderr.1)? {
        return Err(rejected);
    }
    let text = report()?;
    let bytes = text.as_str().as_bytes();
    if !stream_matches(digest(bytes).as_str(),stdout.0.as_str(),bytes.len() as u64,stdout.1) {
        return Err(changed);
    }
    Ok(text)
}

}

#[cfg(not(verus_keep_ghost))]
use crate::bindings::Environment;
#[cfg(not(verus_keep_ghost))]
use crate::compiler::OutputContract;
#[cfg(not(verus_keep_ghost))]
use crate::execution::{self, Method, Operation};
#[cfg(not(verus_keep_ghost))]
use crate::files::{file_identity, relative_path, resolve_program};
#[cfg(not(verus_keep_ghost))]
use crate::original::operation_record_matches;
#[cfg(not(verus_keep_ghost))]
use crate::proved_build::check_owner_proof;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    process: Operation,
    library: (String, u64),
    dependencies: (String, u64),
}

#[cfg(not(verus_keep_ghost))]
pub struct Proof {
    root: PathBuf,
    directory: PathBuf,
    verifier: PathBuf,
    method: Method,
}

#[cfg(not(verus_keep_ghost))]
impl Proof {
    // verus-boundary b73439179ccfdb485834d921bd54e0b75583246e9a069f18304bb37e41f8e2c9 Resolve the verifier and original paths through prepare and construct the method with proof_arguments.
    pub fn new(
        root: &Path,
        scratch: &Path,
        operation: &str,
        verifier: &str,
        source: &str,
    ) -> Result<Self, String> {
        let (root, scratch) = prepare(operation.as_bytes(), || {
            relative_path(source)?;
            let root = root.canonicalize().map_err(|e| e.to_string())?;
            let scratch = root
                .join(scratch)
                .canonicalize()
                .map_err(|e| e.to_string())?;
            let inside = scratch.starts_with(&root);
            Ok(((root, scratch), inside))
        })?;
        let directory = scratch.join(operation);
        let verifier = resolve_program(&root, verifier, None)?;
        let library = directory.join("proof.rlib");
        let output = library.to_str().ok_or("non UTF-8 proof output")?;
        let method = Method {
            owner: "host".into(),
            operation: operation.into(),
            tool: "verus".into(),
            argv: proof_arguments(source, output),
            output_contract: None,
        };
        Ok(Self {
            root,
            directory,
            verifier,
            method,
        })
    }

    // verus-boundary 30afc506bada8bde140c7a85f9c16f83c434d445abbba1990045295d1803331b Create the fresh directory, run the verifier and provide stderr copy and exclusive receipt persistence to finish.
    pub fn run(&self, environment: &Environment) -> Result<(), String> {
        fs::create_dir(&self.directory).map_err(|e| format!("fresh proof operation: {e}"))?;
        let process = execution::run_operation(
            &self.root,
            &self.directory,
            0,
            &self.method,
            &self.verifier,
            environment,
            io::sink(),
            io::stderr(),
        )?;
        let exit = process.exit_code;
        finish(
            process,
            exit,
            |process| {
                io::copy(
                    &mut fs::File::open(self.root.join(&process.stdout.path))
                        .map_err(|e| e.to_string())?,
                    &mut io::stderr(),
                )
                .map_err(|e| e.to_string())?;
                Ok(())
            },
            |process| {
                let receipt = Receipt {
                    process,
                    library: file_identity(&self.directory.join("proof.rlib"))?,
                    dependencies: file_identity(&self.directory.join("proof.rlib.d"))?,
                };
                let mut file =
                    tempfile::NamedTempFile::new_in(&self.directory).map_err(|e| e.to_string())?;
                serde_json::to_writer(&mut file, &receipt).map_err(|e| e.to_string())?;
                file.flush().map_err(|e| e.to_string())?;
                file.persist_noclobber(self.directory.join("receipt.json"))
                    .map_err(|e| e.to_string())?;
                Ok(())
            },
            format!("{} exited {}", self.method.operation, exit),
        )
    }

    // verus-boundary c77d8ed06e25a1f86bcc1f0ed33a557bdc474f74b18fe0288d1fbde90cbc1fea Decode the receipt and supply native paths, hashes and the report reader to invocation and collect_original.
    pub fn collect(
        &self,
        contract: &OutputContract,
        sources: &[String],
        query: impl Fn(Value) -> Result<Value, String>,
    ) -> Result<String, String> {
        let receipt: Receipt = crate::codec::decode(
            &fs::read(self.directory.join("receipt.json")).map_err(|e| e.to_string())?,
        )?;
        let process = receipt.process;
        let stdout = self.directory.join("0.stdout");
        let stderr = self.directory.join("0.stderr");
        let output = self.directory.join("proof.rlib");
        let expected = execution::operation_argv(
            self.verifier.to_str().ok_or("non UTF-8 verifier")?.into(),
            &self.method,
            stdout.strip_prefix(&self.root).map_err(|e| e.to_string())?,
        )?;
        let valid = invocation(
            &process.operation,
            &self.method.operation,
            process.reused_from.is_some(),
            &process.tool,
            &self.method.tool,
            &process.argv,
            &expected,
            &process.cwd,
            self.root.to_str(),
            process.pid,
            process.exit_code,
            &process.executable_sha256,
            || file_identity(&self.verifier).map(|v| v.0),
            self.root.join(&process.stdout.path) == stdout,
            self.root.join(&process.stderr.path) == stderr,
        )?;
        collect_original(
            valid,
            receipt.library,
            || file_identity(&output),
            receipt.dependencies,
            || file_identity(&self.directory.join("proof.rlib.d")),
            (process.stderr.sha256, process.stderr.size),
            || file_identity(&stderr),
            (process.stdout.sha256, process.stdout.size),
            || check_owner_proof(contract, &stdout, &output, sources, query),
            crate::files::sha256,
            format!("{} proof execution identity differs", self.method.operation),
            format!(
                "{} verifier stdout differs from process receipt",
                self.method.operation
            ),
        )
    }
}
