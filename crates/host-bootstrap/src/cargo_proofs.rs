//! Bind independently collected Cargo-Verus library results to one serial build.
#[cfg(verus_keep_ghost)]
use super::{
    artifact_identity::equal_text, ascii_component, valid_ascii_component, verified_cargo as cargo,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{artifact_identity::equal_text, valid_ascii_component};
use vstd::prelude::*;

verus! {
pub fn serial_event(record:&cargo::Cargo) -> (event:cargo::SerialEvent)
    ensures match record {
        cargo::Cargo::Finished{success}=>event==cargo::SerialEvent::Finished{success:*success},
        cargo::Cargo::Message{message}=>if message.level@=="warning"@ || message.level@=="note"@ || message.level@=="help"@ {
            event is Note
        } else { event is Error },
        cargo::Cargo::Script{..}=>event is Note,
        cargo::Cargo::Artifact(_)=>event is Error,
    },
{
    match record {
        cargo::Cargo::Finished{success}=>cargo::SerialEvent::Finished{success:*success},
        cargo::Cargo::Message{message} if !cargo::diagnostic_rejected(&message.level)=>cargo::SerialEvent::Note,
        cargo::Cargo::Script{..}=>cargo::SerialEvent::Note,
        _=>cargo::SerialEvent::Error,
    }
}

pub fn replay_source<'a,T,E,F:FnOnce(T)->Option<(bool,&'a str,String)>,D:FnOnce(T)->E>(
    relative:Option<T>,digest:&str,length:&str,lookup:F,differ:D) -> (out:Result<(),E>)
    where T:Copy,
    requires forall|p:T| lookup.requires((p,)),forall|p:T| differ.requires((p,)),
    ensures match relative {
        None=>out==Ok(()),
        Some(p)=>(out==Ok(()) && lookup.ensures((p,),None::<(bool,&str,String)>)) ||
            (exists|v:(bool,&str,String)| #[trigger] lookup.ensures((p,),Some(v)) &&
            if v.0 && digest@==v.1@ && length@==v.2@ {out==Ok(())}
            else {out.is_err() && differ.ensures((p,),out->Err_0)}),
    },
{
    let Some(p)=relative else {return Ok(());};
    let Some(row)=lookup(p) else {return Ok(());};
    if !cargo::archive_source_matches(row.0,digest,row.1,length,&row.2) {
        return Err(differ(p));
    }
    Ok(())
}

pub fn archive_stream<L:FnOnce()->Result<bool,String>,D:FnOnce()->String>(
    absolute:bool,roots:usize,lexical:L,length:u64,expected:u64,digest:D,wanted:&str)
    -> (out:Result<(),String>)
    requires lexical.requires(()),digest.requires(()),
    ensures ({
        let invalid=out.is_err() && out->Err_0@=="Cargo archive original stream differs"@;
        if !absolute || roots==0 {invalid}
        else {(out.is_err() && lexical.ensures((),Err::<bool,String>(out->Err_0))) ||
            (invalid && lexical.ensures((),Ok::<bool,String>(false))) ||
            (lexical.ensures((),Ok::<bool,String>(true)) && if length!=expected {invalid}
            else {exists|s:String| #[trigger] digest.ensures((),s) &&
                if s@==wanted@ {out==Ok(())} else {invalid}})}
    }),
{
    if !absolute || roots==0 || !lexical()? || length!=expected {
        return Err("Cargo archive original stream differs".to_string());
    }
    let hash=digest();
    assert(digest.ensures((),hash));
    if !equal_text(&hash,wanted) {return Err("Cargo archive original stream differs".to_string());}
    Ok(())
}

pub fn complete_reports<E,F:FnOnce()->E>(rows:&[Option<bool>],count:usize,error:F) -> (out:Result<(),E>)
    requires error.requires(()),
    ensures if rows.len()==count && (forall|i:int| 0<=i<rows.len() ==> rows@[i]==Some(true)) {
        out==Ok(())
    } else {out.is_err() && error.ensures((),out->Err_0)},
{
    if !cargo::successful_proofs(rows,count) {return Err(error());}
    Ok(())
}

pub fn source_coverage(used:usize,declared:usize) -> (out:Result<(),&'static str>)
    ensures out==if used==declared {Ok(())} else {Err("Cargo candidate source missing from compiled target")},
{
    if used!=declared {return Err("Cargo candidate source missing from compiled target");}
    Ok(())
}

pub fn original_stdout(digest:&str,size:u64,expected:&str,length:u64) -> (out:Result<(),&'static str>)
    ensures out==if digest@==expected@ && size==length {Ok(())} else {Err("original Cargo stdout differs")},
{
    if !cargo::content_matches(digest,size,expected,length) {return Err("original Cargo stdout differs");}
    Ok(())
}

pub fn compiler_inputs() -> (names:[&'static str;5])
    ensures names@==seq!["verus","rust_verify","z3","vstd.vir","libvstd.rlib"],
{ ["verus","rust_verify","z3","vstd.vir","libvstd.rlib"] }

pub fn append_outputs<T,E>(paths:&mut Vec<T>,observed:Result<(T,Vec<T>),E>) -> (out:Result<(),E>)
    ensures match observed {
        Err(e)=>out==Err(e) && final(paths)@==old(paths)@,
        Ok((dep,files))=>out==Ok(()) && final(paths)@==old(paths)@.push(dep)+files@,
    },
{
    let (dep,mut files)=observed?;
    paths.push(dep);
    paths.append(&mut files);
    Ok(())
}

pub fn unique_entry<T,E,M:FnOnce()->E,A:FnOnce()->E>(first:Option<T>,another:bool,missing:M,ambiguous:A)
    -> (out:Result<T,E>)
    requires missing.requires(()),ambiguous.requires(()),
    ensures match first {
        None=>out.is_err() && missing.ensures((),out->Err_0),
        Some(t)=>if another {out.is_err() && ambiguous.ensures((),out->Err_0)} else {out==Ok(t)},
    },
{
    let Some(t)=first else {return Err(missing());};
    if another {return Err(ambiguous());}
    Ok(t)
}

pub fn identity_row<T,R,D>(path:T,read:R,empty:D) -> (out:Result<(T,(String,u64)),String>)
    where R:FnOnce(&T)->Result<(String,u64),String>,D:FnOnce(&T)->String,
    requires read.requires((&path,)),empty.requires((&path,)),
    ensures (out.is_err() && read.ensures((&path,),Err::<(String,u64),String>(out->Err_0))) ||
        exists|id:(String,u64)| #[trigger] read.ensures((&path,),Ok::<(String,u64),String>(id)) &&
            if id.1==0 {out.is_err() && empty.ensures((&path,),out->Err_0)}
            else {out==Ok((path,id))},
{
    let pair=read(&path)?;
    let id=nonempty(pair,|| -> (e:String) ensures empty.ensures((&path,),e) {empty(&path)})?;
    Ok((path,id))
}

pub fn remember_target<T,E,F:FnOnce()->E>(previous:Option<T>,candidate:T,matches:bool,error:F)
    -> (out:Result<Option<T>,E>)
    requires error.requires(()),
    ensures if !matches {out==Ok(previous)} else if previous.is_some() {
        out.is_err() && error.ensures((),out->Err_0)
    } else {out==Ok(Some(candidate))},
{
    if !matches {return Ok(previous);}
    if previous.is_some() {return Err(error());}
    Ok(Some(candidate))
}

pub fn receipt_files<T,E,A:FnOnce(T)->Result<T,E>,D:FnOnce()->E>(
    unchanged:bool,files:T,record:A,changed:D) -> (out:Result<T,E>)
    requires record.requires((files,)),changed.requires(()),
    ensures if unchanged {record.ensures((files,),out)} else {out.is_err() && changed.ensures((),out->Err_0)},
{
    if !unchanged {return Err(changed());}
    record(files)
}

pub fn archive_root<L:FnOnce()->Result<bool,String>,T:FnOnce()->Result<bool,String>>(
    unique:bool,schema:&str,same_workspace:bool,count:usize,contains:bool,absolute:bool,lexical:L,target:T)
    -> (out:Result<(),String>)
    requires lexical.requires(()),target.requires(()),
    ensures ({
        let invalid=out.is_err() && out->Err_0@=="Cargo archive root declaration differs"@;
        if !unique || schema@!="chrono-cargo-verus-root/v1"@ || !same_workspace || count==0 || !contains || absolute {invalid}
        else {(out.is_err() && lexical.ensures((),Err::<bool,String>(out->Err_0))) ||
            (invalid && lexical.ensures((),Ok::<bool,String>(false))) ||
            (lexical.ensures((),Ok::<bool,String>(true)) && (
                (out.is_err() && target.ensures((),Err::<bool,String>(out->Err_0))) ||
                (invalid && target.ensures((),Ok::<bool,String>(false))) ||
                (out.is_ok() && target.ensures((),Ok::<bool,String>(true)))))}
    }),
{
    if !unique || !equal_text(schema,"chrono-cargo-verus-root/v1") || !same_workspace || count==0 ||
        !contains || absolute || !lexical()? || !target()? {
        return Err("Cargo archive root declaration differs".to_string());
    }
    Ok(())
}

pub fn record_proof<T,F:FnOnce()->bool>(pending:&mut Option<T>,raw:T,reason:bool,verification:bool,accept:F)
    -> (out:Result<bool,&'static str>)
    requires accept.requires(()),
    ensures if reason || !verification {out==Ok(false) && *final(pending)==*old(pending)}
        else {(out==Ok(true) && *final(pending)==Some(raw) && accept.ensures((),true)) ||
            (out==Err("unbound verifier reports") && *final(pending)==*old(pending) && accept.ensures((),false))},
{
    if reason || !verification {return Ok(false);}
    if !accept() {return Err("unbound verifier reports");}
    *pending=Some(raw);
    Ok(true)
}

pub fn proof_process<S:FnOnce()->Result<bool,String>,T:FnOnce()->Result<bool,String>>(
    record:bool,original:bool,stdout:bool,stderr:bool,stream:S,tool:T)->(out:Result<(),String>)
    requires stream.requires(()),tool.requires(()),
    ensures out.is_ok() ==> record && original && stdout && stderr &&
        stream.ensures((),Ok::<bool,String>(true)) && tool.ensures((),Ok::<bool,String>(true)),
        out.is_err() ==> (out->Err_0@=="Cargo proof process identity differs"@ &&
            (!record || !original || !stdout || !stderr || stream.ensures((),Ok::<bool,String>(false)) ||
                tool.ensures((),Ok::<bool,String>(false)))) ||
            stream.ensures((),Err::<bool,String>(out->Err_0)) ||
            (stream.ensures((),Ok::<bool,String>(true)) && tool.ensures((),Err::<bool,String>(out->Err_0))),
{
    if !record || !original || !stdout || !stderr || !stream()? || !tool()? {
        return Err("Cargo proof process identity differs".to_string());
    }
    Ok(())
}

pub fn archive_artifact(dependency_path:bool,artifact_path:bool,dependency:bool,artifact:bool,length:u64)
    -> (out:Result<(),&'static str>)
    ensures out==if dependency_path && artifact_path && dependency && artifact && length!=0 {Ok(())}
        else {Err("Cargo archive compiler artifact or dependency differs")},
{
    if !dependency_path || !artifact_path || !dependency || !artifact || length==0 {
        return Err("Cargo archive compiler artifact or dependency differs");
    }
    Ok(())
}


pub fn dependency_summary(accepted:bool,count:&[u8]) -> (valid:bool)
    ensures valid==(accepted && count.len()>0 && forall|i:int| 0<=i<count.len() ==> 48<=(#[trigger] count@[i])<=57),
{
    if !accepted || count.len()==0 {return false;}
    let mut i=0;
    while i<count.len()
        invariant i<=count.len(),forall|j:int| 0<=j<i ==> 48<=(#[trigger] count@[j])<=57,
        decreases count.len()-i,
    {
        if count[i]<48 || count[i]>57 {return false;}
        i+=1;
    }
    true
}

pub fn bind_pending<'a>(pending:&mut Option<&'a str>,selected:bool,accepted:bool)
    -> (bound:Result<Option<&'a str>,bool>)
    ensures if !accepted {bound==Err(false) && *final(pending)==*old(pending)}
        else if !selected {bound==Ok(None) && *final(pending)==*old(pending)}
        else {*final(pending)==None && match *old(pending) {
            Some(raw)=>bound==Ok(Some(raw)),
            None=>bound==Err(true),
        }},
{
    if !accepted {return Err(false);}
    if !selected {return Ok(None);}
    match pending.take(){Some(raw)=>Ok(Some(raw)),None=>Err(true)}
}

pub fn proof_target(kinds:&Vec<String>,types:&Vec<String>) -> (out:Result<bool,()>)
    ensures out==if kinds.len()==1 && (kinds@[0]@=="lib"@ || kinds@[0]@=="example"@) {
        if types.len()==1 && types@[0]@=="lib"@ {Ok(true)} else {Err(())}
    } else {Ok(false)},
{
    if kinds.len()!=1 || (!equal_text(kinds[0].as_str(),"lib") && !equal_text(kinds[0].as_str(),"example")) {
        return Ok(false);
    }
    if types.len()!=1 || !equal_text(types[0].as_str(),"lib") {return Err(());}
    Ok(true)
}

pub fn path_component<T,P,A>(parent: bool, current: bool, path: T, pop: P, append: A)
    -> (out: Result<T,&'static str>)
    where P: FnOnce(T) -> (T,bool), A: FnOnce(T) -> T,
    requires pop.requires((path,)), append.requires((path,)),
    ensures if parent {
        (exists|rest:T| #[trigger] pop.ensures((path,),(rest,false))
            && out == Err("compiler source path escapes its root")) ||
        (out.is_ok() && pop.ensures((path,),(out->Ok_0,true)))
    } else if current { out == Ok(path) }
    else { out.is_ok() && append.ensures((path,),out->Ok_0) },
{
    if parent {
        let (rest, removed) = pop(path);
        checked_parent(removed)?;
        Ok(rest)
    } else if current { Ok(path) }
    else { Ok(append(path)) }
}

pub fn append_packages(argv: &mut Vec<String>, packages: &[String])
    ensures final(argv).len() == old(argv).len() + 2*packages.len(),
        final(argv)@.take(old(argv).len() as int) == old(argv)@,
        forall|i:int| 0 <= i < packages.len() ==>
            (#[trigger] final(argv)@[old(argv).len()+2*i])@ == "--package"@
            && final(argv)@[old(argv).len()+2*i+1]@ == packages@[i]@,
{
    let ghost initial = argv@;
    assert(initial.take(initial.len() as int) =~= initial);
    let mut i = 0;
    while i < packages.len()
        invariant i <= packages.len(), initial == old(argv)@,
            argv.len() == initial.len() + 2*i, argv@.take(initial.len() as int) == initial,
            forall|j:int| 0 <= j < i ==>
                (#[trigger] argv@[initial.len()+2*j])@ == "--package"@
                && argv@[initial.len()+2*j+1]@ == packages@[j]@,
        decreases packages.len()-i,
    {
        let ghost before = argv@;
        argv.push("--package".to_string());
        argv.push(packages[i].as_str().to_string());
        assert(argv@.take(initial.len() as int) =~= before.take(initial.len() as int));
        assert(argv@[initial.len()+2*i]@ == "--package"@);
        assert(argv@[initial.len()+2*i+1]@ == packages@[i as int]@);
        i += 1;
    }
}

pub fn checked_parent(popped:bool)->(out:Result<(),&'static str>)
    ensures out==if popped {Ok(())} else {Err("compiler source path escapes its root")},
{
    if popped {Ok(())} else {Err("compiler source path escapes its root")}
}

pub fn archive_invocation(invocation:bool,reused:bool,stdout:bool,tool:Option<&str>,expected:&str)
    -> (out:Result<(),&'static str>)
    ensures out==if invocation && !reused && stdout && tool.is_some() && tool.unwrap()@==expected@ {Ok(())}
        else {Err("Cargo archive invocation differs")},
{
    if invocation && !reused && stdout {
        if let Some(id)=tool {
            if equal_text(id,expected) {return Ok(());}
        }
    }
    Err("Cargo archive invocation differs")
}

pub fn collected_output<F:FnOnce()->Result<String,String>>(include:bool,report_text:&str,encode:F)
    -> (out:Result<String,String>)
    requires encode.requires(()),
    ensures if include {encode.ensures((),out)} else {out.is_ok() && out->Ok_0@==report_text@},
{
    if include {encode()} else {Ok(report_text.to_string())}
}


/// Cargo creates a proof operation under the caller's canonical host directory.
pub fn operation_directory(inside_host: bool, operation: &[u8]) -> (accepted: bool)
    ensures accepted == (inside_host && ascii_component(operation@)),
{
    inside_host && valid_ascii_component(operation)
}
fn admit_directory(inside_host: bool, operation:&[u8]) -> (out:Result<(),String>)
    ensures out.is_ok() == (inside_host && ascii_component(operation@)),
        out.is_err() ==> out->Err_0@ == "invalid Cargo proof operation directory"@,
{
    if !operation_directory(inside_host,operation) {
        return Err("invalid Cargo proof operation directory".to_string());
    }
    Ok(())
}

pub open spec fn package_name(name:Seq<u8>) -> bool {
    name.len() > 0 && forall|j:int| 0 <= j < name.len() ==> cargo::crate_name_byte(name[j]) || name[j] == 45
}

/// The host counts distinct names with its ordered set.
pub fn package_selection(names:&[String], distinct:usize) -> (out:Result<(),String>)
    ensures out.is_ok() == (names.len() > 0 && names.len() == distinct &&
        forall|i:int| 0 <= i < names.len() ==> package_name(vstd::utf8::encode_utf8(names@[i]@))),
        out.is_err() ==> out->Err_0@ == "expected unique Cargo package names"@,
{
    if names.len() == 0 || distinct != names.len() { return Err("expected unique Cargo package names".to_string()); }
    let mut i = 0;
    while i < names.len()
        invariant 0 <= i <= names.len() == distinct, distinct > 0,
            forall|j:int| 0 <= j < i ==> package_name(vstd::utf8::encode_utf8(names@[j]@)),
        decreases names.len()-i,
    {
        if !cargo::cargo_name(names[i].as_str().as_bytes(),true) {
            assert(!package_name(vstd::utf8::encode_utf8(names@[i as int]@)));
            return Err("expected unique Cargo package names".to_string());
        }
        i += 1;
    }
    Ok(())
}

#[derive(PartialEq, Eq, Debug)]
pub enum Layout { Library, Example }

pub fn output_directories(layout: Layout) -> (out: (&'static str,Option<&'static str>))
    ensures out == match layout {
        Layout::Library => ("deps",None),
        Layout::Example => ("examples",Some("examples")),
    },
{
    match layout {
        Layout::Library => ("deps",None),
        Layout::Example => ("examples",Some("examples")),
    }
}

pub fn target_layout<'a>(names:&'a [String], kinds:&[String], target:&str)
    -> (out:Result<(Layout,&'a String,&'a String),String>)
    ensures
        out.is_ok() == (names.len() == 2 && kinds.len() == 1 && (kinds@[0]@ == "lib"@ || kinds@[0]@ == "example"@)),
        out.is_ok() ==> out->Ok_0.1 == &names@[0] && out->Ok_0.2 == &names@[1]
            && ((out->Ok_0.0 is Library) == (kinds@[0]@ == "lib"@)),
        out.is_err() ==> out->Err_0@ == if names.len() != 2 { "unexpected Cargo library outputs"@ }
            else { "unsupported Cargo target "@ + target@ },
{
    if names.len() != 2 { return Err("unexpected Cargo library outputs".to_string()); }
    let layout = if kinds.len() == 1 && equal_text(kinds[0].as_str(),"lib") { Layout::Library }
        else if kinds.len() == 1 && equal_text(kinds[0].as_str(),"example") { Layout::Example }
        else {
            let mut error = "unsupported Cargo target ".to_string();
            error.push_str(target);
            return Err(error);
        };
    Ok((layout,&names[0],&names[1]))
}

pub fn fingerprint_paths<T,L,U>(legacy:bool, direct:bool, published:bool, classic:L, unit:U, target:&str)
    -> (out:Result<T,String>)
    where L:FnOnce()->Option<T>, U:FnOnce()->Option<T>,
    requires classic.requires(()), unit.requires(()),
    ensures if !direct && !published {
        out.is_err() && out->Err_0@ == "unexpected published library for "@ + target@
    } else {
        (out.is_ok() && if legacy { classic.ensures((),Some(out->Ok_0)) } else { unit.ensures((),Some(out->Ok_0)) }) ||
        (out.is_err() && out->Err_0@ == "invalid Cargo fingerprint paths for "@ + target@ &&
            if legacy { classic.ensures((),None::<T>) } else { unit.ensures((),None::<T>) })
    },
{
    if !direct && !published {
        let mut error = "unexpected published library for ".to_string();
        error.push_str(target);
        return Err(error);
    }
    let selected = if legacy { classic() } else { unit() };
    match selected {
        Some(layout) => Ok(layout),
        None => {
            let mut error = "invalid Cargo fingerprint paths for ".to_string();
            error.push_str(target);
            Err(error)
        }
    }
}

pub fn output_files<T>(library:T, metadata:T, vir:T, published:T, include:bool) -> (files:Vec<T>)
    ensures files@ == if include { seq![library,metadata,vir,published] } else { seq![library,metadata,vir] },
{
    let mut files = vec![library,metadata,vir];
    if include { files.push(published); }
    files
}

pub fn check_publication<T,F>(files:&[T], read:F, target:&str) -> (out:Result<(),String>)
    where F:Fn(&T)->Result<(String,u64),String>,
    requires forall|file:&T| read.requires((file,)),
    ensures if files.len() != 4 { out == Ok(()) }
        else {
            (out.is_err() && read.ensures((&files@[3],),Err::<(String,u64),String>(out->Err_0))) ||
            exists|p:(String,u64)| #[trigger] read.ensures((&files@[3],),Ok::<(String,u64),String>(p)) && (
                (out.is_err() && read.ensures((&files@[0],),Err::<(String,u64),String>(out->Err_0))) ||
                exists|l:(String,u64)| #[trigger] read.ensures((&files@[0],),Ok::<(String,u64),String>(l))
                    && if p.0@ == l.0@ && p.1 == l.1 { out == Ok(()) }
                       else { out.is_err() && out->Err_0@ == "published library differs for "@ + target@ }
            )
        },
{
    if files.len() == 4 {
        let p = read(&files[3])?;
        let l = read(&files[0])?;
        if !cargo::content_matches(p.0.as_str(),p.1,l.0.as_str(),l.1) {
            let mut error = "published library differs for ".to_string();
            error.push_str(target);
            return Err(error);
        }
    }
    Ok(())
}

pub fn nonempty<F:FnOnce()->String>(identity:(String,u64), error:F) -> (out:Result<(String,u64),String>)
    requires error.requires(()),
    ensures if identity.1 == 0 { out.is_err() && error.ensures((),out->Err_0) }
        else { out == Ok(identity) },
{
    if identity.1 == 0 { Err(error()) } else { Ok(identity) }
}

}

#[cfg(not(verus_keep_ghost))]
use crate::bindings::Environment;
#[cfg(not(verus_keep_ghost))]
use crate::compiler::{OutputContract, proof_rows};
#[cfg(not(verus_keep_ghost))]
use crate::execution::{self, Method, Operation};
#[cfg(not(verus_keep_ghost))]
use crate::files::{checked_path, file_identity, resolve_program};
#[cfg(not(verus_keep_ghost))]
use crate::original::operation_record_matches;
#[cfg(not(verus_keep_ghost))]
use crate::proved_build::{SourcePaths, bind_dependency, bounded, persist};
#[cfg(not(verus_keep_ghost))]
use crate::verified_cargo::{self as cargo, Artifact, Cargo, SerialEvent, SerialProofs};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::value::RawValue;
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs, io,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
type Identity = (String, u64);

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Metadata {
    packages: Vec<Package>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Package {
    id: String,
    name: String,
    manifest_path: PathBuf,
    targets: Vec<crate::verified_cargo::Target>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
struct Library {
    package: String,
    package_id: String,
    kind: String,
    target: String,
    manifest: PathBuf,
    source: PathBuf,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    packages: Vec<String>,
    process: Operation,
    inventory: BTreeMap<String, Library>,
    files: BTreeMap<PathBuf, Identity>,
}

#[cfg(not(verus_keep_ghost))]
struct Original<'a> {
    package: &'a str,
    artifact: Artifact,
    proof: &'a str,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7ad5bbfe52fd8b464e659ea4d7d3336e3c5655ec9c07f5dd37551502811c4059 Render std::io::Error for the host process.
fn io_error(error: io::Error) -> String {
    error.to_string()
}

/// Cargo supplies the package ID and target. With --jobs 1 the verifier's raw
/// object precedes its own library artifact. No work is launched by the reader.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0e7c1f528732f09c42064384098a36ca1a1419cb6fa6c9acf2f1143bf75d0478 Decode the Cargo byte stream and bind native target indexes with verified diagnostics, serial transitions and pending proofs.
fn collect_records<'a>(
    mut bytes: &'a [u8],
    libraries: &'a BTreeMap<String, Library>,
) -> Result<BTreeMap<String, Original<'a>>, String> {
    let mut pending = None;
    let mut state = SerialProofs::new(libraries.len());
    let mut results = BTreeMap::new();
    while !bytes.trim_ascii_start().is_empty() {
        bytes = bytes.trim_ascii_start();
        // cargo-verus prints the standard library's human summary even when
        // Cargo's message format is JSON and only workspace roots use JSON.
        if let Some(remainder) = bytes.strip_prefix(b"verification results:: ") {
            let (line, remaining) = remainder.split_at(
                remainder
                    .iter()
                    .position(|b| *b == b'\n')
                    .ok_or("truncated dependency summary")?,
            );
            let count = line
                .strip_suffix(b" verified, 0 errors")
                .ok_or("invalid dependency summary")?;
            if !dependency_summary(state.accept(SerialEvent::Note), count) {
                return Err("unexpected dependency summary".into());
            }
            bytes = remaining;
            continue;
        }
        let mut stream = serde_json::Deserializer::from_slice(bytes).into_iter::<&RawValue>();
        let raw = stream
            .next()
            .ok_or("missing Cargo record")?
            .map_err(|e| e.to_string())?
            .get();
        bytes = &bytes[stream.byte_offset()..];
        #[derive(Deserialize)]
        struct Header {
            reason: Option<String>,
            #[serde(rename = "verification-results")]
            verification: Option<serde::de::IgnoredAny>,
        }
        let header: Header = serde_json::from_str(raw).map_err(|e| e.to_string())?;
        if record_proof(
            &mut pending,
            raw,
            header.reason.is_some(),
            header.verification.is_some(),
            || state.accept(SerialEvent::Proof),
        )? {
            continue;
        }
        let record: Cargo = serde_json::from_str(raw).map_err(|e| e.to_string())?;
        match record {
            Cargo::Artifact(artifact) => {
                let requested = libraries.iter().enumerate().find(|(_, (_, lib))| {
                    cargo::library_selected(
                        &artifact,
                        &lib.package_id,
                        &lib.manifest.to_string_lossy(),
                        &lib.source.to_string_lossy(),
                        &lib.target,
                        &lib.kind,
                    )
                });
                let selected = requested.as_ref().map(|(i, _)| *i);
                let accepted = state.accept(SerialEvent::Artifact {
                    selected,
                    fresh: artifact.fresh,
                });
                let proof = bind_pending(&mut pending, selected.is_some(), accepted).map_err(
                    |missing| {
                        if let (true, Some((_, (name, _)))) = (missing, requested) {
                            format!("missing verifier report for {name}")
                        } else {
                            format!(
                                "unbound Cargo result for {} in {}",
                                artifact.target.name, artifact.package_id
                            )
                        }
                    },
                )?;
                if let (Some((_, (name, library))), Some(proof)) = (requested, proof) {
                    results.insert(
                        name.clone(),
                        Original {
                            package: &library.package,
                            artifact,
                            proof,
                        },
                    );
                }
            }
            other => {
                if !state.accept(serial_event(&other)) {
                    return Err("invalid Cargo evidence sequence".into());
                }
            }
        }
    }
    if !state.complete() {
        let missing: Vec<_> = libraries
            .keys()
            .filter(|name| !results.contains_key(*name))
            .collect();
        return Err(format!("incomplete Cargo proof inventory: {missing:?}"));
    }
    Ok(results)
}

#[cfg(not(verus_keep_ghost))]
pub struct Build {
    root: PathBuf,
    directory: PathBuf,
    manifest: String,
    tool: PathBuf,
    operation: String,
}
#[cfg(not(verus_keep_ghost))]
impl Build {
    // verus-boundary 6277f42ec590d2ce1b0acc4f6ea9c6365b5fea743e1f1398c79e7c9c18febce4 Canonicalize the host and operation directory for admit_directory and resolve manifest and executable paths.
    pub fn new(
        root: &Path,
        directory: &str,
        operation: &str,
        tool: &str,
        manifest: &str,
    ) -> Result<Self, String> {
        let root = root.canonicalize().map_err(io_error)?;
        let directory = root.join(directory).canonicalize().map_err(io_error)?;
        admit_directory(directory.starts_with(&root), operation.as_bytes())?;
        checked_path(&root, manifest)?;
        let tool = resolve_program(&root, tool, None)?
            .canonicalize()
            .map_err(io_error)?;
        Ok(Self {
            root,
            directory: directory.join(operation),
            manifest: manifest.into(),
            tool,
            operation: operation.into(),
        })
    }

    // verus-boundary f6f10cba74b865c608f3dd80d7efd9708d65384e70109960f80990b9ba13ac3d Supply distinct package count, manifest and native target directory to package_selection and append_packages.
    fn method(&self, packages: &[String]) -> Result<Method, String> {
        package_selection(packages, packages.iter().collect::<BTreeSet<_>>().len())?;
        let mut argv = vec![
            "build".into(),
            "--locked".into(),
            "--fwd-verus-args-to".into(),
            "roots".into(),
            "--manifest-path".into(),
            self.manifest.clone(),
        ];
        append_packages(&mut argv, packages);
        argv.extend([
            "--target-dir".into(),
            self.directory
                .join("target")
                .to_str()
                .ok_or("target path must be UTF-8")?
                .into(),
            "--config".into(),
            r#"build.rustflags=["-Zbinary-dep-depinfo","-Zchecksum-hash-algorithm=sha256"]"#.into(),
            "--lib".into(),
            "--examples".into(),
            "--message-format=json".into(),
            "--jobs".into(),
            "1".into(),
            "--".into(),
            "--no-cheating".into(),
            "--no-external-by-default".into(),
            "--num-threads".into(),
            "2".into(),
            "--output-json".into(),
            "-Zchecksum-hash-algorithm=sha256".into(),
        ]);
        Ok(Method {
            owner: "host".into(),
            operation: self.operation.clone(),
            tool: "cargo-verus".into(),
            argv,
            output_contract: None,
        })
    }

    // verus-boundary 7f3f8923c826c94b5262a8f29532c4465f7883e88a42b2881cfbc5ea002acb17 Join Cargo paths using output_directories, target_layout, fingerprint_paths and output_files for all layout and publication decisions.
    fn output_paths(&self, original: &Original<'_>) -> Result<(PathBuf, Vec<PathBuf>), String> {
        let artifact = &original.artifact;
        let debug = self.directory.join("target/debug");
        let target = &artifact.target.name;
        let (layout, reported, meta) =
            target_layout(&artifact.filenames, &artifact.target.kind, target)?;
        let (legacy, published) = output_directories(layout);
        let legacy_dir = debug.join(legacy);
        let published_dir = published.map_or_else(|| debug.clone(), |dir| debug.join(dir));
        let metadata = PathBuf::from(meta);
        let library = metadata.with_extension("rlib");
        let published = published_dir.join(format!("lib{target}.rlib"));
        let reported = Path::new(reported);
        let names = vec![
            library.to_str().ok_or("invalid library path")?.to_owned(),
            meta.clone(),
        ];
        let publish = reported == published;
        let layout = fingerprint_paths(
            metadata.parent() == Some(&legacy_dir),
            reported == library,
            publish,
            || {
                cargo::compiler_library_paths(
                    legacy_dir.as_os_str().as_encoded_bytes(),
                    target.as_bytes(),
                    &names,
                    artifact.executable.is_some(),
                )
            },
            || {
                cargo::unit_library_paths(
                    debug.join("build").as_os_str().as_encoded_bytes(),
                    original.package.as_bytes(),
                    target.as_bytes(),
                    &names,
                    artifact.executable.is_some(),
                )
            },
            target,
        )?;
        let dependency =
            PathBuf::from(String::from_utf8(layout.dependency).map_err(|e| e.to_string())?);
        let vir = metadata.with_extension("vir");
        Ok((
            dependency,
            output_files(library, metadata, vir, published, publish),
        ))
    }

    // verus-boundary 041ccb0afd2b2c67c4158ae1277f6cd8d75943fa2fb9d3439d2adf87e4b13f67 Provide the live file_identity reader to check_publication after resolving the target layout.
    fn outputs(&self, original: &Original<'_>) -> Result<(PathBuf, Vec<PathBuf>), String> {
        let (dependency, files) = self.output_paths(original)?;
        check_publication(&files, |p| file_identity(p), &original.artifact.target.name)?;
        Ok((dependency, files))
    }

    // verus-boundary 6c3182c1ef3d5e09b392ac00a2890564636e3c4d6aef8d2395aac8002e9cf4d9 Enumerate workspace paths and join the verified compiler inventory before reading native file identities.
    fn inputs(
        &self,
        libraries: &BTreeMap<String, Library>,
    ) -> Result<BTreeMap<PathBuf, Identity>, String> {
        let mut paths = vec![
            self.root.join(&self.manifest),
            self.root.join(&self.manifest).with_file_name("Cargo.lock"),
            self.tool.clone(),
        ];
        let dist = self.tool.parent().ok_or("invalid cargo-verus path")?;
        for name in compiler_inputs() {
            paths.push(dist.join(name));
        }
        for lib in libraries.values() {
            paths.push(lib.manifest.clone());
            paths.push(lib.source.clone());
        }
        Self::identities(paths)
    }

    // verus-boundary 4f7af47ab3bf6d18554892d18e8882d75f1a521e0b48062b06d020aa45578b7f Resolve Cargo output paths and enumerate originals for verified dependency and file accumulation.
    fn files(
        &self,
        originals: &BTreeMap<String, Original<'_>>,
    ) -> Result<BTreeMap<PathBuf, Identity>, String> {
        let mut paths = Vec::new();
        for original in originals.values() {
            append_outputs(&mut paths, self.outputs(original))?;
        }
        Self::identities(paths)
    }

    // verus-boundary ab89bb781c129d28b513bc96b0d283d8e96661cbaa9158035bc6cb8512c27a1a Map paths through native digest IO and diagnostic formatting with verified identity and empty-file handling.
    fn identities(paths: Vec<PathBuf>) -> Result<BTreeMap<PathBuf, Identity>, String> {
        paths
            .into_iter()
            .map(|p| {
                identity_row(
                    p,
                    |p| file_identity(p).map_err(|e| format!("{}: {e}", p.display())),
                    |p| format!("empty compiler artifact {}", p.display()),
                )
            })
            .collect()
    }

    // verus-boundary 8256ce0c82aadc3b0f39d4c6053a78344568e995124c1bdbb31442b83269a044 Load Cargo metadata, enumerate library targets, run commands and persist native records after verified package selection and input stability checks.
    pub fn run(&self, packages: &[String], environment: &Environment) -> Result<(), String> {
        let method = self.method(packages)?;
        fs::create_dir(&self.directory).map_err(io_error)?;
        let cargo = resolve_program(&self.root, "cargo", None)?;
        let metadata = crate::bindings::capture(
            &self.root,
            &cargo,
            &[
                "metadata",
                "--format-version",
                "1",
                "--no-deps",
                "--locked",
                "--manifest-path",
                &self.manifest,
            ],
            environment,
        )?;
        let metadata: Metadata =
            serde_json::from_str(&crate::bindings::output_text(metadata, "cargo metadata")?)
                .map_err(|e| e.to_string())?;
        let mut inventory = BTreeMap::new();
        for name in packages {
            let mut candidates = metadata.packages.iter().filter(|p| &p.name == name);
            let package = unique_entry(
                candidates.next(),
                candidates.next().is_some(),
                || format!("unknown workspace package {name}"),
                || format!("ambiguous Cargo package {name}"),
            )?;
            let count = inventory.len();
            for target in &package.targets {
                if !proof_target(&target.kind, &target.crate_types).map_err(|()| {
                    format!("expected library crate-type for {name}/{}", target.name)
                })? {
                    continue;
                }
                let kind = &target.kind[0];
                let key = format!("{name}/{kind}/{}", target.name);
                let lib = Library {
                    package: name.clone(),
                    package_id: package.id.clone(),
                    kind: kind.clone(),
                    target: target.name.clone(),
                    manifest: package.manifest_path.clone(),
                    source: PathBuf::from(&target.src_path),
                };
                if inventory.insert(key, lib).is_some() {
                    return Err(format!("duplicate Cargo target in {name}"));
                }
            }
            if inventory.len() == count {
                return Err(format!("missing Cargo proof targets for {name}"));
            }
        }
        let before = self.inputs(&inventory)?;
        let mut environment = environment.clone();
        environment.insert("RUSTC_BOOTSTRAP".into(), "1".into());
        let process = execution::run_operation(
            &self.root,
            &self.directory,
            0,
            &method,
            &self.tool,
            &environment,
            io::sink(),
            io::stderr(),
        )?;
        if process.exit_code != 0 {
            return Err(format!(
                "cargo-verus exited {}, original {}",
                process.exit_code, process.stdout.path
            ));
        }
        let raw = bounded(&self.root.join(&process.stdout.path))?;
        let originals = collect_records(&raw, &inventory)?;
        let files = self.inputs(&inventory)?;
        let files = receipt_files(
            files == before,
            files,
            |mut files| {
                files.extend(self.files(&originals)?);
                Ok(files)
            },
            || "Cargo proof inputs changed during compilation".to_string(),
        )?;
        persist(
            &self.directory.join("receipt.json"),
            &Receipt {
                packages: packages.to_vec(),
                process,
                inventory,
                files,
            },
        )
    }

    // verus-boundary 8bf4cfed98174aadc3d0e77d8347e1ec2febeb7e750fd646a96fd34accdefe7e Request report text from the host Cargo collector.
    pub fn collect(
        &self,
        package: &str,
        contract: &OutputContract,
        manifest: &str,
        sources: &[String],
    ) -> Result<String, String> {
        self.collect_output(package, contract, manifest, sources, false)
    }

    // verus-boundary b07a313cfc1e06ef22fc82c178abdfc5e5802b880b7f85a276f73b61241a2b2b Request the serialized original from the host Cargo collector.
    pub fn collect_original(
        &self,
        package: &str,
        contract: &OutputContract,
        manifest: &str,
        sources: &[String],
    ) -> Result<String, String> {
        self.collect_output(package, contract, manifest, sources, true)
    }

    // verus-boundary cec9e250ae15eb1e65cbe28adbcf27cd5d8328ffef9ed60629798f64b57d278b Resolve canonical targets, compare file maps and bind native outputs with verified stdout identity and target uniqueness.
    fn collect_output(
        &self,
        package: &str,
        contract: &OutputContract,
        manifest: &str,
        sources: &[String],
        include_original: bool,
    ) -> Result<String, String> {
        let receipt_path = self.directory.join("receipt.json");
        let receipt_bytes = bounded(&receipt_path)?;
        let receipt: Receipt = serde_json::from_slice(&receipt_bytes).map_err(|e| e.to_string())?;
        let process = &receipt.process;
        let method = self.method(&receipt.packages)?;
        let mut argv = vec![
            self.tool
                .to_str()
                .ok_or("cargo-verus path must be UTF-8")?
                .into(),
        ];
        argv.extend(method.argv);
        let stdout = self.directory.join("0.stdout");
        let stderr = self.directory.join("0.stderr");
        proof_process(
            operation_record_matches(
                &process.tool,
                "cargo-verus",
                &process.argv,
                &argv,
                &process.cwd,
                self.root.to_str().ok_or("host path must be UTF-8")?,
                process.pid,
                process.exit_code,
            ),
            crate::owner_proof::original_for(
                &process.operation,
                &self.operation,
                process.reused_from.is_some(),
            ),
            self.root.join(&process.stdout.path) == stdout,
            self.root.join(&process.stderr.path) == stderr,
            || Ok(file_identity(&stderr)? == (process.stderr.sha256.clone(), process.stderr.size)),
            || Ok(file_identity(&self.tool)?.0 == process.executable_sha256),
        )?;
        let raw = bounded(&stdout)?;
        original_stdout(
            &crate::files::sha256(&raw),
            raw.len() as u64,
            &process.stdout.sha256,
            process.stdout.size,
        )?;
        let originals = collect_records(&raw, &receipt.inventory)?;
        let root_source = checked_path(&self.root, sources.first().ok_or("missing proof root")?)?
            .canonicalize()
            .map_err(io_error)?;
        let manifest = checked_path(&self.root, manifest)?;
        let mut matches = receipt
            .inventory
            .iter()
            .filter(|(_, lib)| lib.package == package && lib.manifest == manifest);
        let mut found = None;
        for (name, lib) in &mut matches {
            found = remember_target(
                found,
                name,
                lib.source.canonicalize().map_err(io_error)? == root_source,
                || format!("ambiguous Cargo proof for {package}"),
            )?;
        }
        let name = found.ok_or_else(|| format!("missing Cargo proof target for {package}"))?;
        let original = &originals[name];
        let mut files = self.inputs(&receipt.inventory)?;
        files.extend(self.files(&originals)?);
        if let Some(path) = files
            .keys()
            .chain(receipt.files.keys())
            .find(|p| files.get(*p) != receipt.files.get(*p))
        {
            return Err(format!(
                "Cargo proof artifact differs in {} while collecting {package}: {}",
                self.operation,
                path.display()
            ));
        }
        if !cargo::one_successful_proof(&proof_rows(contract, &[original.proof])?) {
            return Err(format!("unverified Cargo proof {package}"));
        }
        let (dep, outputs) = self.outputs(original)?;
        let required = sources
            .iter()
            .map(|s| checked_path(&self.root, s))
            .collect::<Result<Vec<_>, _>>()?;
        let dependency = bind_dependency(
            &self.root.join(&self.manifest),
            &dep,
            &outputs[..2],
            &required,
            SourcePaths::Resolved,
        )?;
        collected_output(include_original, original.proof, || {
            // Collection has already checked the raw serial Cargo stream, target, files,
            // and compiler checksums. Export those same observations before scratch expires.
            let library = &receipt.inventory[name];
            let artifact = &outputs[0];
            let (artifact_sha256, artifact_length) = &receipt.files[artifact];
            serde_json::to_string(&serde_json::json!({
            "schema": "chrono-cargo-verus-root/v1",
            "workspace": self.manifest,
            "receipt": {"path":receipt_path,"sha256":crate::files::sha256(&receipt_bytes),"length":receipt_bytes.len()},
            "target": library,
            "artifact": {"path": artifact, "sha256": artifact_sha256, "length": artifact_length},
            "dep_info": {"path": dep, "original": String::from_utf8(dependency).map_err(|e| e.to_string())?},
            "report_sha256": crate::files::sha256(original.proof.as_bytes()),
        }))
        .map_err(|error| error.to_string())
        })
    }
}
/// Read a root from the same completed serial stream and verify the archived compiler bytes.
/// Archive paths belong to the original host. Replay never opens those absolute paths.
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Replay {
    receipt: Receipt,
    stdout: String,
    contract: OutputContract,
    roots: Vec<SelectedRoot>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SelectedRoot {
    path: String,
    original: RootOriginal,
    sources: BTreeMap<PathBuf, Identity>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RootOriginal {
    schema: String,
    workspace: String,
    target: Library,
    dep_info: DependencyOriginal,
    artifact: ArtifactIdentity,
    report_sha256: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DependencyOriginal {
    path: PathBuf,
    original: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ArtifactIdentity {
    path: PathBuf,
    sha256: String,
    length: u64,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7350334eeb80a7a3c5ab91145f278c78d5eae5e04e1984a1d5c5aa1e90eef53d Enumerate OS path components and delegate skip, append and checked parent selection to path_component.
fn lexical(path: &Path) -> Result<PathBuf, String> {
    use std::path::Component;
    path.components().try_fold(PathBuf::new(), |path, part| {
        path_component(
            part == Component::ParentDir,
            part == Component::CurDir,
            path,
            |mut path| {
                let removed = path.pop();
                (path, removed)
            },
            |mut path| {
                path.push(part);
                path
            },
        )
        .map_err(str::to_owned)
    })
}

#[cfg(not(verus_keep_ghost))]
impl Replay {
    // verus-boundary 99173ba87df0d1267eebed8251ec8e991970e2bc90e92532a20b860327e91e9c Parse archive records, normalize paths and index checksums under verified invocation, target, source selection and completeness checks.
    pub fn validate(
        &self,
        check: impl FnOnce(&OutputContract, &[&str]) -> Result<Vec<Option<bool>>, String>,
    ) -> Result<BTreeMap<String, String>, String> {
        let process = &self.receipt.process;
        let cwd = Path::new(&process.cwd);
        archive_stream(
            cwd.is_absolute(),
            self.roots.len(),
            || Ok(lexical(cwd)? == cwd),
            self.stdout.len() as u64,
            process.stdout.size,
            || crate::files::sha256(self.stdout.as_bytes()),
            &process.stdout.sha256,
        )?;
        let workspace = &self.roots[0].original.workspace;
        let stdout = cwd.join(&process.stdout.path);
        let directory = stdout.parent().ok_or("missing Cargo output parent")?;
        let tool = process.argv.first().ok_or("missing Cargo executable")?;
        let build = Build {
            root: cwd.into(),
            directory: directory.into(),
            manifest: workspace.clone(),
            tool: tool.into(),
            operation: process.operation.clone(),
        };
        let mut argv = vec![tool.clone()];
        argv.extend(build.method(&self.receipt.packages)?.argv);
        archive_invocation(
            operation_record_matches(
                &process.tool,
                "cargo-verus",
                &process.argv,
                &argv,
                &process.cwd,
                &process.cwd,
                process.pid,
                process.exit_code,
            ),
            process.reused_from.is_some(),
            stdout == directory.join("0.stdout"),
            self.receipt
                .files
                .get(Path::new(tool))
                .map(|id| id.0.as_str()),
            &process.executable_sha256,
        )?;
        let originals = collect_records(self.stdout.as_bytes(), &self.receipt.inventory)?;
        let mut seen = BTreeSet::new();
        let mut reports = Vec::new();
        for selected in &self.roots {
            let row = &selected.original;
            archive_root(
                seen.insert(&selected.path),
                &row.schema,
                &row.workspace == workspace,
                selected.sources.len(),
                selected.sources.contains_key(Path::new(&selected.path)),
                Path::new(&selected.path).is_absolute(),
                || Ok(lexical(Path::new(&selected.path))? == Path::new(&selected.path)),
                || Ok(lexical(&row.target.source)? == cwd.join(&selected.path)),
            )?;
            let mut matches = self
                .receipt
                .inventory
                .iter()
                .filter(|(_, target)| *target == &row.target);
            let (name, _) = unique_entry(
                matches.next(),
                matches.next().is_some(),
                || "Cargo archive target absent",
                || "Cargo archive target is ambiguous",
            )?;
            let original = &originals[name];
            if crate::files::sha256(original.proof.as_bytes()) != row.report_sha256 {
                return Err("Cargo report differs from its serial target".into());
            }
            reports.push(original.proof);
            let (dep, files) = build.output_paths(original)?;
            archive_artifact(
                dep == row.dep_info.path,
                files[0] == row.artifact.path,
                self.receipt.files.get(&dep)
                    == Some(&(
                        crate::files::sha256(row.dep_info.original.as_bytes()),
                        row.dep_info.original.len() as u64,
                    )),
                self.receipt.files.get(&files[0])
                    == Some(&(row.artifact.sha256.clone(), row.artifact.length)),
                row.artifact.length,
            )?;
            let mut used = BTreeSet::new();
            let base = cwd.join(workspace);
            let base = base.parent().ok_or("workspace manifest parent missing")?;
            for line in row
                .dep_info
                .original
                .lines()
                .filter_map(|l| l.strip_prefix("# checksum:sha256="))
            {
                let (digest, tail) = line
                    .split_once(" file_len:")
                    .ok_or("malformed Cargo checksum")?;
                let (length, path) = tail.split_once(' ').ok_or("malformed Cargo source path")?;
                let physical = lexical(&base.join(path))?;
                replay_source(
                    physical.strip_prefix(cwd).ok(),
                    digest,
                    length,
                    |relative| {
                        selected.sources.get(relative).map(|(wanted, bytes)| {
                            (
                                used.insert(relative.to_owned()),
                                wanted.as_str(),
                                bytes.to_string(),
                            )
                        })
                    },
                    |path| format!("Cargo candidate source differs: {}", path.display()),
                )?;
            }
            source_coverage(used.len(), selected.sources.len())?;
        }
        let verified = check(&self.contract, &reports)?;
        complete_reports(
            &verified,
            reports.len(),
            || "Cargo archive lacks an entire-root proof",
        )?;
        Ok(self
            .roots
            .iter()
            .zip(reports)
            .map(|(selected, report)| {
                (
                    selected.path.clone(),
                    crate::files::sha256(report.as_bytes()),
                )
            })
            .collect())
    }
}
