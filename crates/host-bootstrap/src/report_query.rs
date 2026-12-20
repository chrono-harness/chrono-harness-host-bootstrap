//! Read the producer's original build evidence for release consumers.
#[cfg(verus_keep_ghost)]
use super::artifact_identity;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity;
use vstd::prelude::*;

verus! {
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
    io::Read,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Revision {
    commit: String,
    tree: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "operation", rename_all = "kebab-case", deny_unknown_fields)]
enum Query {
    Checkout {
        profile: String,
    },
    Retained {
        profile: String,
        platform: NativePlatform,
        revision: Option<Revision>,
        source: SourceObservation,
        report: String,
        directory: PathBuf,
    },
    Streams {
        report: String,
    },
    Source {},
    Platform {},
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
// verus-boundary a5dab17b0ce225c729bf77f1e42dbc79b913f496f0b6401798f0f469ee565bd3 Decode the JSON query, provide Git, checkout and filesystem readers to retained_producer and retained_report and serialize the selected producer response.
pub fn read(root: &Path, environment: &Environment, input: impl Read) -> Result<Value, String> {
    let query: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    match query {
        Query::Checkout { profile: path } => {
            let native = native_platform()?;
            let source = source::observe(root, environment);
            let producer = Producer::read(&path, &native, &|path| profile::read(root, path, b""))?;
            let raw = profile::read(
                root,
                producer
                    .profile
                    .report_path
                    .as_deref()
                    .ok_or("missing bootstrap report path")?,
                b".chrono-harness/state/",
            )?;
            let report = producer.validate(&raw, &source, &|path| {
                profile::read(root, path, b".chrono-harness/state/")
            })?;
            Ok(
                json!({"source":source,"platform":native,"report":std::str::from_utf8(&raw).map_err(|e|e.to_string())?,
                "summary":summary(&producer,&report)}),
            )
        }
        Query::Retained {
            profile: path,
            platform,
            revision,
            source,
            report,
            directory,
        } => {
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
        }
        Query::Streams { report } => Ok(json!(streams(&crate::codec::decode(report.as_bytes())?))),
        Query::Source {} => Ok(json!(source::observe(root, environment))),
        Query::Platform {} => Ok(json!(native_platform()?)),
    }
}
