//! Read the producer's original build evidence for release consumers.
#[cfg(verus_keep_ghost)]
use super::artifact_identity;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity;
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost),derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost),serde(tag = "operation",rename_all = "kebab-case",deny_unknown_fields))]
enum Query<P,R,S,D> {
    Checkout {profile:String},
    Retained {profile:String,platform:P,revision:Option<R>,source:S,report:String,directory:D},
    Streams {report:String},
    Source {},
    Platform {},
}

fn dispatch<P,R,S,D,T,C,H,L,O,N>(q:Query<P,R,S,D>,checkout:C,retained:H,streams:L,source:O,platform:N)
    -> (out:T)
    where C:FnOnce(String)->T,H:FnOnce(String,P,Option<R>,S,String,D)->T,
        L:FnOnce(String)->T,O:FnOnce()->T,N:FnOnce()->T,
    requires forall|path:String| checkout.requires((path,)),
        forall|p:String,n:P,r:Option<R>,s:S,t:String,d:D| retained.requires((p,n,r,s,t,d)),
        forall|report:String| streams.requires((report,)),source.requires(()),platform.requires(()),
    ensures match q {
        Query::Checkout{profile}=>checkout.ensures((profile,),out),
        Query::Retained{profile,platform:native,revision,source:observed,report,directory}=>
            retained.ensures((profile,native,revision,observed,report,directory),out),
        Query::Streams{report}=>streams.ensures((report,),out),
        Query::Source{}=>source.ensures((),out),
        Query::Platform{}=>platform.ensures((),out),
    },
{
    match q {
        Query::Checkout{profile}=>checkout(profile),
        Query::Retained{profile,platform,revision,source,report,directory}=>
            retained(profile,platform,revision,source,report,directory),
        Query::Streams{report}=>streams(report),
        Query::Source{}=>source(),
        Query::Platform{}=>platform(),
    }
}

/// Only an absent offer may stream directly. Preserve negotiation failure without a second decode.
pub(crate) fn delivery<R,T,S,B>(offer:Result<Option<R>,String>,args:T,stream:S,bulk:B)
    ->(out:Result<(),String>)
    where S: FnOnce(T)->Result<(),String>, B: FnOnce(R,T)->Result<(),String>,
    requires offer==Ok::<Option<R>,String>(None) ==> stream.requires((args,)),
        forall|r:R| offer==Ok::<Option<R>,String>(Some(r)) ==> #[trigger] bulk.requires((r,args)),
    ensures match offer {
        Err(e)=>out==Err::<(),String>(e),
        Ok(None)=>stream.ensures((args,),out),
        Ok(Some(r))=>bulk.ensures((r,args),out),
    },
{
    match offer? {
        None => stream(args),
        Some(r) => bulk(r,args),
    }
}

pub fn checkout_report<'a,T,R,V>(path:Option<&'a str>,read:R,validate:V)
    -> (out:Result<(Vec<u8>,T),String>)
    where R:FnOnce(&'a str)->Result<Vec<u8>,String>,V:FnOnce(&[u8])->Result<T,String>,
    requires forall|p:&'a str| read.requires((p,)),forall|b:&[u8]| validate.requires((b,)),
    ensures match path {
        None=>out.is_err() && out->Err_0@=="missing bootstrap report path"@,
        Some(p)=> (out.is_err() && read.ensures((p,),Err::<Vec<u8>,String>(out->Err_0)))
            || exists|raw:Vec<u8>,b:&[u8]| read.ensures((p,),Ok::<Vec<u8>,String>(raw)) && b@==raw@
                && match out {
                    Ok((bytes,value))=>bytes@==raw@ && validate.ensures((b,),Ok::<T,String>(value)),
                    Err(e)=>validate.ensures((b,),Err::<T,String>(e)),
                },
    },
{
    let p=match path {Some(p)=>p,None=>return Err("missing bootstrap report path".to_string())};
    let raw=read(p)?;
    let report=validate(raw.as_slice())?;
    Ok((raw,report))
}

/// An externally requested revision requires both observed Git identities.
pub fn revision_matches(commit: Option<&str>, tree: Option<&str>, requested_commit: &str,
    requested_tree: &str) -> (matched: bool)
    ensures matched == match (commit, tree) {
        (Some(c), Some(t)) => c@ == requested_commit@ && t@ == requested_tree@,
        _ => false,
    },
{
    match (commit, tree) {
        (Some(c), Some(t)) => artifact_identity::equal_text(c, requested_commit)
            && artifact_identity::equal_text(t, requested_tree),
        _ => false,
    }
}
pub fn retained_producer<'a,T,F,C>(commit:Option<&str>,tree:Option<&str>,
    revision:Option<(&'a str,&'a str)>, fixed:F, checkout:C) -> (out:Result<T,String>)
    where F:FnOnce(&'a str,&'a str)->Result<T,String>, C:FnOnce()->Result<T,String>,
    requires checkout.requires(()), forall|c:&'a str,t:&'a str| fixed.requires((c,t)),
    ensures match revision {
        None => checkout.ensures((),out),
        Some((c,t)) => if commit.is_some() && tree.is_some() && commit.unwrap()@ == c@ && tree.unwrap()@ == t@ {
            fixed.ensures((c,t),out)
        } else {
            out.is_err() && out->Err_0@ == "original producer source commit or tree differs from requested revision"@
        }
    },
{
    match revision {
        None => checkout(),
        Some((c,t)) => {
            if !revision_matches(commit,tree,c,t) {
                return Err("original producer source commit or tree differs from requested revision".to_string());
            }
            fixed(c,t)
        }
    }
}

pub fn retained_report<T,F:FnOnce()->Result<T,String>>(absolute:bool, validate:F) -> (out:Result<T,String>)
    requires validate.requires(()),
    ensures if absolute { validate.ensures((),out) }
        else { out.is_err() && out->Err_0@ == "original stream directory must be absolute"@ },
{
    if !absolute { return Err("original stream directory must be absolute".to_string()); }
    validate()
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    bindings::{Environment, NativePlatform, native_platform},
    construction::Report,
    original::Producer,
    profile,
    source::{self, Committed, SourceObservation},
};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9f17abee33ec23f57693a313b69d4fad0b47bc50053b108db8523fe7be182113 Supply direct streams or Receiver reads, checked JSON handling and verified writes to delivery.
pub fn serve<T: serde::Serialize>(
    offer: Result<Option<chrono_bulk::Receiver>, String>,
    input: impl Read,
    out: impl Write,
    query: impl FnOnce(&mut dyn Read) -> Result<T, String>,
) -> Result<(), String> {
    delivery(
        offer,
        (input, out, query),
        |(mut input, mut out, query)| {
            let reply = query(&mut input)?;
            serde_json::to_writer(&mut out, &reply).map_err(|e| e.to_string())?;
            out.flush().map_err(|e| e.to_string())
        },
        |receiver, (input, out, query)| {
            let request = receiver.read(input)?;
            let reply = query(&mut request.as_slice())?;
            let bytes = serde_json::to_vec(&reply).map_err(|e| e.to_string())?;
            receiver.write(out, &bytes)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Revision {
    commit: String,
    tree: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3b59507c7bd47af4eef62361a393a31f853bdef8e5862839281356799ff8313a Serialize stdout and stderr descriptors in producer operation order.
fn streams(report: &Report) -> Vec<Value> {
    report
        .operations
        .iter()
        .flat_map(|op| [json!(op.stdout), json!(op.stderr)])
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dcecacb731b8401a888b4c41b0b14769c118d5872c211a1bd4db5fc9488b6543 Serialize installation destinations, installed entries and stream descriptors.
fn summary(producer: &Producer, report: &Report) -> Value {
    json!({
        "destinations":producer.profile.install.iter().map(|item| &item.destination).collect::<Vec<_>>(),
        "installed":report.installed,
        "streams":streams(report),
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 52076a4c0ed45995133db409578c73930a873f3e0179cc79b1bd7392e7fb44b3 Decode the JSON query and supply native Git and filesystem readers, validation and JSON serialization to dispatch, checkout_report and retained report policies.
pub fn read(root: &Path, environment: &Environment, input: impl Read) -> Result<Value, String> {
    let query: Query<NativePlatform, Revision, SourceObservation, PathBuf> =
        serde_json::from_reader(input).map_err(|e| e.to_string())?;
    dispatch(
        query,
        |path| {
            let native = native_platform()?;
            let source = source::observe(root, environment);
            let producer = Producer::read(&path, &native, &|path| profile::read(root, path, b""))?;
            let (raw, report) = checkout_report(
                producer.profile.report_path.as_deref(),
                |path| profile::read(root, path, b".chrono-harness/state/"),
                |raw| {
                    producer.validate(raw, &source, &|path| {
                        profile::read(root, path, b".chrono-harness/state/")
                    })
                },
            )?;
            Ok(
                json!({"source":source,"platform":native,"report":std::str::from_utf8(&raw).map_err(|e|e.to_string())?,
                "summary":summary(&producer,&report)}),
            )
        },
        |path, platform, revision, source, report, directory| {
            let producer = retained_producer(
                source.commit.as_deref(),
                source.tree.as_deref(),
                revision
                    .as_ref()
                    .map(|r| (r.commit.as_str(), r.tree.as_str())),
                |commit, tree| {
                    let fixed = Committed::new(root, environment, commit, tree)?;
                    Producer::read(&path, &platform, &|path| fixed.read(path))
                },
                || Producer::read(&path, &platform, &|path| profile::read(root, path, b"")),
            )?;
            let report = retained_report(directory.is_absolute(), || {
                producer.validate(report.as_bytes(), &source, &|path| {
                    fs::read(crate::files::checked_path(&directory, path)?)
                        .map_err(|e| e.to_string())
                })
            })?;
            Ok(summary(&producer, &report))
        },
        |report| Ok(json!(streams(&crate::codec::decode(report.as_bytes())?))),
        || Ok(json!(source::observe(root, environment))),
        || Ok(json!(native_platform()?)),
    )
}
