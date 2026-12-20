//! 本宿主共享启动产物；安装前校验全部原件，SDK 和工具不从产物中执行。
#[cfg(verus_keep_ghost)]
use super::{
    Executable, artifact_identity, disjoint_homes, name_member, names_subset, same_name_list,
    same_payload, selected_matches, startup_mode, stream_matches, text_list_equal, unique_names,
    valid_names,
};

#[cfg(verus_keep_ghost)]
use super::construction::{BuildFailure, ConstructionSteps, completed_prefix, execute_ordered};
#[cfg(not(verus_keep_ghost))]
use crate::construction::{ConstructionSteps, NativeSteps, execute_ordered};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{
    self as policy, artifact_identity, disjoint_homes, names_subset, selected_matches,
    startup_mode, stream_matches, text_list_equal, valid_names,
};
use vstd::prelude::*;

verus! {
pub fn manifest_admission(schema:&str,config:&str,expected:&str,hash:&str,registered:&str,
    source:bool,platform:bool,names:&Vec<String>,profiles:&Vec<String>) -> (out:Result<(),&'static str>)
    ensures out==if schema@=="chrono-host-startup-artifact/v1"@ && config@==expected@ && hash@==registered@
        && source && platform && same_name_list(names@,profiles@) {Ok(())}
        else {Err("startup source, platform or registration differs")},
{
    if !artifact_identity::equal_text(schema,"chrono-host-startup-artifact/v1")
        || !artifact_identity::equal_text(config,expected) || !artifact_identity::equal_text(hash,registered)
        || !source || !platform || !text_list_equal(names,profiles) {
        return Err("startup source, platform or registration differs");
    }
    Ok(())
}

pub fn producer_outcome<F:FnOnce()->String>(exit:Option<i32>,describe:F) -> (out:Result<(),BuildFailure>)
    requires describe.requires(()),
    ensures if exit==Some(0i32) {out==Ok(())}
        else {out.is_err() && out->Err_0.exit_code==exit && describe.ensures((),out->Err_0.message)},
{
    if exit==Some(0) {return Ok(());}
    Err(BuildFailure{exit_code:exit,message:describe()})
}

pub fn installed_profile(schema:&str,expected:&Vec<String>,profiles:&Vec<String>,selected:&Vec<String>)
    -> (out:Result<(),&'static str>)
    ensures out==if schema@=="chrono-host-startup-install/v1"@ && same_name_list(expected@,profiles@)
        && (forall|i:int| 0<=i<selected.len() ==> name_member(profiles@,(#[trigger] selected@[i])@)) {Ok(())}
        else {Err("startup profile was not installed for declared consumer")},
{
    if !artifact_identity::equal_text(schema,"chrono-host-startup-install/v1") ||
        !text_list_equal(expected,profiles) || !names_subset(selected,profiles) {
        return Err("startup profile was not installed for declared consumer");
    }
    Ok(())
}


pub fn install_writes<T:ConstructionSteps<String>,R:FnOnce()->Result<(),String>>(
    unchanged:bool,count:usize,steps:&mut T,receipt:R) -> (out:Result<(),String>)
    requires receipt.requires(()),
    ensures ({
        let before=old(steps).trace();
        let trace=final(steps).trace();
        let n=trace.len()-before.len();
        if !unchanged {
            trace==before && out.is_err() && out->Err_0@=="startup consumer source changed before installation"@
        } else {
            (n==count && completed_prefix(before,trace,n) && receipt.ensures((),out)) ||
            (out.is_err() && 0<n<=count && completed_prefix(before,trace,n-1)
                && trace.last().0==n-1 && trace.last().1==out)
        }
    }),
{
    if !unchanged {return Err("startup consumer source changed before installation".to_string());}
    execute_ordered(count,steps)?;
    receipt()
}

/// Check installed tools in order, then the report, then each original stream and the local SDK.
pub fn verify_installation<T: ConstructionSteps<BuildFailure>, S: ConstructionSteps<BuildFailure>, R, L>(
    source_matches: bool, tool_count: usize, tools: &mut T, reports: R,
    stream_count: usize, streams: &mut S, local: L,
) -> (out: Result<(), BuildFailure>)
    where R: FnOnce() -> Result<(Vec<u8>, Vec<u8>), BuildFailure>, L: FnOnce() -> Result<(), BuildFailure>,
    requires reports.requires(()), local.requires(()),
    ensures ({
        let t0 = old(tools).trace();
        let t1 = final(tools).trace();
        let s0 = old(streams).trace();
        let s1 = final(streams).trace();
        let n = t1.len() - t0.len();
        let m = s1.len() - s0.len();
        if !source_matches {
            t1 == t0 && s1 == s0 && out.is_err() && out->Err_0.exit_code == None && out->Err_0.message@ == "startup installation source differs"@
        } else {
            (out.is_err() && s1 == s0 && 0 < n <= tool_count && completed_prefix(t0,t1,n-1)
                && t1.last() == ((n-1) as usize,out)) ||
            (n == tool_count && completed_prefix(t0,t1,n) && (
                (out.is_err() && s1 == s0 && reports.ensures((),Err::<(Vec<u8>,Vec<u8>),BuildFailure>(out->Err_0))) ||
                (exists|pair:(Vec<u8>,Vec<u8>)|
                    #[trigger] reports.ensures((),Ok::<(Vec<u8>,Vec<u8>),BuildFailure>(pair)) &&
                    if pair.0@ != pair.1@ {
                        s1 == s0 && out.is_err() && out->Err_0.exit_code == None && out->Err_0.message@ == "installed startup report differs"@
                    } else {
                        (out.is_err() && 0 < m <= stream_count && completed_prefix(s0,s1,m-1)
                            && s1.last() == ((m-1) as usize,out)) ||
                        (m == stream_count && completed_prefix(s0,s1,m) && local.ensures((),out))
                    })
            ))
        }
    }),
{
    if !source_matches { return Err(BuildFailure::from("startup installation source differs".to_string())); }
    execute_ordered(tool_count, tools)?;
    let pair = reports()?;
    if !artifact_identity::equal_bytes(pair.0.as_slice(), pair.1.as_slice()) {
        return Err(BuildFailure::from("installed startup report differs".to_string()));
    }
    execute_ordered(stream_count, streams)?;
    local()
}

pub fn consumer_sdk<F>(
    count: usize, cargo: &str, rustc: &str, versions: (Option<&str>, Option<&str>),
    local: Option<Vec<Executable>>, decode: F,
) -> (out: Result<Vec<Executable>, String>)
    where F: FnOnce() -> Result<Vec<Executable>, String>,
    requires decode.requires(()),
    ensures if count != 2 || versions.0.is_none() || versions.1.is_none()
        || versions.0->Some_0@ != cargo@ || versions.1->Some_0@ != rustc@ {
        out.is_err() && out->Err_0@ == "startup consumer toolchain differs"@
    } else if local.is_none() {
        out.is_err() && out->Err_0@ == "startup consumer executable bindings are missing"@
    } else {
        (out.is_err() && decode.ensures((),Err::<Vec<Executable>,String>(out->Err_0))) ||
        (exists|producer:Vec<Executable>| #[trigger] decode.ensures((),Ok::<Vec<Executable>,String>(producer)) &&
            if local->Some_0.len() == producer.len() && (forall|i:int| 0 <= i < producer.len() ==>
                same_payload(&local->Some_0@[i], #[trigger] &producer@[i])) {
                out == Ok(local->Some_0)
            } else {
                out.is_err() && out->Err_0@ == "startup consumer executable binding differs"@
            })
    },
{
    let (Some(c), Some(r)) = versions else {
        return Err("startup consumer toolchain differs".to_string());
    };
    if count != 2 || !artifact_identity::equal_text(c, cargo) || !artifact_identity::equal_text(r, rustc) {
        return Err("startup consumer toolchain differs".to_string());
    }
    let Some(bindings) = local else {
        return Err("startup consumer executable bindings are missing".to_string());
    };
    let producer = decode()?;
    if !same_sdk(&bindings, &producer, true) {
        return Err("startup consumer executable binding differs".to_string());
    }
    Ok(bindings)
}

pub fn installed_sdk(local: &Vec<Executable>, recorded: Option<&Vec<Executable>>)
    -> (out: Result<(), String>)
    ensures out.is_ok() == (recorded.is_some() && local.len() == recorded->Some_0.len() &&
        forall|i:int| 0 <= i < local.len() ==>
            same_payload(#[trigger] &local@[i], &recorded->Some_0@[i]) &&
            local@[i].path@ == recorded->Some_0@[i].path@),
        out.is_err() ==> out->Err_0@ == "installed local executable provenance differs"@,
{
    if let Some(expected) = recorded {
        if same_sdk(local, expected, false) { return Ok(()); }
    }
    Err("installed local executable provenance differs".to_string())
}

pub fn installed_stream(digest: &str, expected: &str, size: u64, declared: u64)
    -> (out: Result<(), String>)
    ensures out.is_ok() == (digest@ == expected@ && size == declared),
        out.is_err() ==> out->Err_0@ == "installed startup original process stream differs"@,
{
    if !stream_matches(digest, expected, size, declared) {
        return Err("installed startup original process stream differs".to_string());
    }
    Ok(())
}

pub fn require_tool<F: FnOnce() -> String>(observed: Result<bool, String>, mismatch: F)
    -> (out: Result<(), String>)
    requires mismatch.requires(()),
    ensures match observed {
        Err(e) => out == Err(e),
        Ok(true) => out == Ok(()),
        Ok(false) => out.is_err() && mismatch.ensures((),out->Err_0),
    },
{
    if !observed? { return Err(mismatch()); }
    Ok(())
}

pub fn publish_export<E,C,R,M,O>(unchanged:bool,changed:C,retain:R,move_files:M,output:O)
    -> (out:Result<(),E>)
    where C:FnOnce()->E,R:FnOnce()->Result<(),E>,M:FnOnce()->Result<(),E>,O:FnOnce()->Result<(),E>,
    requires changed.requires(()),retain.requires(()),move_files.requires(()),output.requires(()),
    ensures if !unchanged {out.is_err() && changed.ensures((),out->Err_0)} else {
        (out.is_err() && retain.ensures((),out)) ||
        (retain.ensures((),Ok::<(),E>(())) && (
            (out.is_err() && move_files.ensures((),out)) ||
            (move_files.ensures((),Ok::<(),E>(())) && output.ensures((),out))
        ))
    },
{
    if !unchanged {return Err(changed());}
    retain()?;
    move_files()?;
    output()
}


pub fn registration_ready(schema:&str,profiles:usize,consumers:usize) -> (out:Result<(),&'static str>)
    ensures out==if schema@=="chrono-host-startup/v1"@ && profiles>0 && consumers>0 {Ok(())}
        else {Err("invalid host startup registration")},
{
    if !artifact_identity::equal_text(schema,"chrono-host-startup/v1") || profiles==0 || consumers==0 {
        return Err("invalid host startup registration");
    }
    Ok(())
}

pub fn installation_lists(expected:&Vec<String>,actual:&Vec<String>,reported:&Vec<String>,
    hashes:&Vec<String>,installed:&Vec<String>)->(out:Result<(),&'static str>)
    ensures out==if !same_name_list(actual@,expected@) || !same_name_list(reported@,expected@) {
        Err("startup install set differs")
    } else if hashes.len()!=expected.len() || !same_name_list(hashes@,installed@) {
        Err("startup original report payload differs")
    } else {Ok(())},
{
    if !text_list_equal(actual,expected) || !text_list_equal(reported,expected) {
        return Err("startup install set differs");
    }
    if hashes.len()!=expected.len() || !text_list_equal(hashes,installed) {
        return Err("startup original report payload differs");
    }
    Ok(())
}

pub fn same_sdk(local:&Vec<Executable>,producer:&Vec<Executable>,relocate:bool) -> (valid:bool)
    ensures valid==(local.len()==producer.len() && forall|i:int| 0<=i<local.len() ==>
        same_payload(#[trigger] &local@[i],&producer@[i]) && (relocate || local@[i].path@==producer@[i].path@)),
{
    if local.len()!=producer.len() {return false;}
    let mut i=0;
    while i<local.len()
        invariant i<=local.len(),local.len()==producer.len(),
            forall|j:int| 0<=j<i ==> same_payload(#[trigger] &local@[j],&producer@[j]) && (relocate || local@[j].path@==producer@[j].path@),
        decreases local.len()-i,
    {
        if !selected_matches(&local[i],&producer[i],relocate) {return false;}
        i+=1;
    }
    true
}

pub fn startup_tool(unique:bool,digest:&str,expected:&str,size:u64,declared:u64,mode:u32) -> (accepted:bool)
    ensures accepted==(unique && digest@==expected@ && size==declared && 0<mode<=511),
{
    unique && stream_matches(digest,expected,size,declared) && startup_mode(mode)
}

pub fn installed_tool<E,M:FnOnce()->Result<u32,E>>(digest:&str,expected:&str,size:u64,declared:u64,mode:M,required:u32)
    -> (out:Result<bool,E>)
    requires mode.requires(()),
    ensures if digest@!=expected@ || size!=declared {out==Ok(false)}
        else {match out {
            Err(e)=>mode.ensures((),Err::<u32,E>(e)),
            Ok(valid)=>exists|actual:u32| #[trigger] mode.ensures((),Ok::<u32,E>(actual)) && valid==(actual==required),
        }},
{
    if !stream_matches(digest,expected,size,declared) {return Ok(false);}
    let actual=mode()?;
    assert(mode.ensures((),Ok::<u32,E>(actual)));
    Ok(actual==required)
}


pub open spec fn overlaps(a: Seq<u8>, b: Seq<u8>) -> bool {
    (a.len() <= b.len() && a == b.take(a.len() as int)
        && (a.len() == b.len() || b[a.len() as int] == 47))
    || (b.len() <= a.len() && b == a.take(b.len() as int)
        && (b.len() == a.len() || a[b.len() as int] == 47))
}

fn separate(directory: &[u8], reserved: &str) -> (safe: bool)
    ensures safe == !overlaps(directory@, vstd::utf8::encode_utf8(reserved@)),
{
    let bytes = reserved.as_bytes();
    proof {
        assert((directory@ == bytes@.take(directory@.len() as int))
            == (directory@ =~= bytes@.take(directory@.len() as int)));
        assert((bytes@ == directory@.take(bytes@.len() as int))
            == (bytes@ =~= directory@.take(bytes@.len() as int)));
    }
    disjoint_homes(directory, bytes)
}

pub fn isolated_transfer(directory: &[u8]) -> (safe: bool)
    ensures safe == (
        !overlaps(directory@, vstd::utf8::encode_utf8(".chrono-harness/cache"@))
        && !overlaps(directory@, vstd::utf8::encode_utf8(".chrono-harness/state"@))
        && !overlaps(directory@, vstd::utf8::encode_utf8(".chrono-harness/bin"@))
        && !overlaps(directory@, vstd::utf8::encode_utf8(".chrono-harness/ci"@))),
{
    separate(directory, ".chrono-harness/cache") && separate(directory, ".chrono-harness/state")
        && separate(directory, ".chrono-harness/bin") && separate(directory, ".chrono-harness/ci")
}

pub fn declared_profiles(selected: &Vec<String>, available: &Vec<String>) -> (valid: bool)
    ensures valid == (selected@.len() > 0 && unique_names(selected@)
        && forall|i: int| 0 <= i < selected@.len()
            ==> name_member(available@, (#[trigger] selected@[i])@)),
{
    !selected.is_empty() && valid_names(selected) && names_subset(selected, available)
}


pub fn observed_original<B, E>(input: Result<B, (bool, E)>) -> (result: Result<Option<B>, E>)
    ensures result == match input {
        Ok(bytes) => Ok(Some(bytes)),
        Err((true, _)) => Ok(None),
        Err((false, e)) => Err(e),
    },
{
    match input {
        Ok(bytes) => Ok(Some(bytes)),
        Err((true, _)) => Ok(None),
        Err((false, e)) => Err(e),
    }
}

pub fn retain_original<E, F: FnOnce() -> Result<(), E>>(
    existing: Result<Option<&[u8]>, E>, expected: &[u8], create: F,
) -> (result: Result<bool, E>)
    requires create.requires(()),
    ensures match existing {
        Err(error) => result == Err(error),
        Ok(Some(bytes)) => result == Ok(bytes@ == expected@),
        Ok(None) => match result {
            Ok(kept) => kept && create.ensures((), Ok::<(), E>(())),
            Err(error) => create.ensures((), Err::<(), E>(error)),
        },
    },
{
    let missing = matches!(&existing, Ok(None));
    let accepted = original_matches(existing, expected)?;
    if missing { create()?; }
    Ok(accepted)
}

pub enum Checkout<T> { Linked, Unclean(T, Ghost<Option<bool>>, Ghost<bool>), Clean(T) }

pub fn checkout<T, F: FnOnce() -> (T, Option<bool>, bool)>(primary: bool, observe: F)
    -> (out: Checkout<T>)
    requires primary ==> observe.requires(()),
    ensures match out {
        Checkout::Linked => !primary,
        Checkout::Clean(value) => primary && observe.ensures((), (value, Some(false), false)),
        Checkout::Unclean(value, dirty, error) => primary && (dirty@ != Some(false) || error@)
            && observe.ensures((), (value, dirty@, error@)),
    },
{
    if !primary { return Checkout::Linked; }
    let (value, dirty, error) = observe();
    if dirty != Some(false) || error {
        Checkout::Unclean(value, Ghost(dirty), Ghost(error))
    } else { Checkout::Clean(value) }
}

/// Only an absent or identical original can be published. Keep the original IO error.
pub fn original_matches<E>(observed: Result<Option<&[u8]>, E>, bytes: &[u8])
    -> (allowed: Result<bool, E>)
    ensures allowed == match observed {
        Err(e) => Err(e),
        Ok(Some(old)) => Ok(old@ == bytes@),
        Ok(None) => Ok(true),
    },
{
    match observed {
        Err(e) => Err(e),
        Ok(None) => Ok(true),
        Ok(Some(old)) => Ok(artifact_identity::equal_bytes(old, bytes)),
    }
}
}
#[cfg(not(verus_keep_ghost))]
use crate::codec::decode;
#[cfg(not(verus_keep_ghost))]
use crate::files::{resolve_program, sha256};
#[cfg(not(verus_keep_ghost))]
use crate::{
    bindings::{self, Environment, NativePlatform},
    construction::{BuildFailure, Report},
    environment,
    original::Producer,
    profile::{self, Profile},
    source::{self, SourceObservation},
    verified_bindings::Executable,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    io::Write,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
const INSTALL: &str = ".chrono-harness/state/startup-install.json";

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProfileEntry {
    config: String,
    build: bool,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Registration {
    schema: String,
    directory: String,
    profiles: BTreeMap<String, ProfileEntry>,
    consumers: BTreeMap<String, Vec<String>>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Reference {
    path: String,
    sha256: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct File {
    path: String,
    destination: String,
    sha256: String,
    size: u64,
    mode: u32,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct ArtifactProfile {
    config: String,
    config_sha256: String,
    report: Reference,
    files: Vec<File>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    schema: String,
    source: SourceObservation,
    platform: NativePlatform,
    config: String,
    config_sha256: String,
    profiles: BTreeMap<String, ArtifactProfile>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Installation {
    schema: String,
    binding: String,
    consumer: String,
    profiles: Vec<String>,
    source: SourceObservation,
    local_executables: BTreeMap<String, Vec<Executable>>,
}

#[cfg(not(verus_keep_ghost))]
struct SelectedProfile {
    config_sha256: String,
    producer: Producer,
    raw: Vec<u8>,
}
#[cfg(not(verus_keep_ghost))]
pub struct Shared {
    config: String,
    config_sha256: String,
    registration: Registration,
    profiles: BTreeMap<String, SelectedProfile>,
    transfer: PathBuf,
}
#[cfg(not(verus_keep_ghost))]
struct Validated {
    manifest: Manifest,
    originals: BTreeMap<String, Vec<u8>>,
    reports: BTreeMap<String, Report>,
    payloads: BTreeMap<String, Vec<u8>>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 124a6b5a0fcf136da0e3c9069de349f55dc9064f71972d1b828e93e6675c37bb Encode a native serde value as pretty JSON with the required terminal LF.
fn encode(value: &impl Serialize) -> Result<Vec<u8>, String> {
    let mut bytes = serde_json::to_vec_pretty(value).map_err(|e| e.to_string())?;
    bytes.push(b'\n');
    Ok(bytes)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3549d42a47cf86fdecb63382bac84da2168dda434f130129f3c4dda3701eccba Create parent directories and write bytes through an exclusive OS file handle.
fn write_new(path: &Path, bytes: &[u8]) -> Result<(), String> {
    fs::create_dir_all(path.parent().ok_or("missing startup parent")?)
        .map_err(|e| e.to_string())?;
    fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .and_then(|mut f| f.write_all(bytes))
        .map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 847c19b8b12640eb31ac20c664dfcb055058334026d0bb62a43b07fcc8eb90ce Map the filesystem NotFound observation for observed_original.
fn existing_original(path: &Path) -> Result<Option<Vec<u8>>, std::io::Error> {
    observed_original(
        fs::read(path).map_err(|error| (error.kind() == std::io::ErrorKind::NotFound, error)),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2fbe4e85be67aabc30e84ad83c70aa39aa84e92c5186009f436c7866ce16132e Supply observed file bytes and the exclusive file writer to retain_original.
fn retain(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let existing = existing_original(path);
    if !retain_original(
        existing
            .as_ref()
            .map(|value| value.as_deref())
            .map_err(ToString::to_string),
        bytes,
        || write_new(path, bytes),
    )? {
        return Err("startup original differs".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e2e274c6a89444c97c7eda74d2cb7c77e583d3a6f86cb71fd7ae65a2f70c4a29 Write, chmod and persist a tempfile on the destination filesystem.
pub(crate) fn replace(path: &Path, bytes: &[u8], mode: u32) -> Result<(), String> {
    let parent = path.parent().ok_or("missing startup destination parent")?;
    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    let mut temporary = tempfile::Builder::new()
        .prefix(".startup-")
        .tempfile_in(parent)
        .map_err(|e| e.to_string())?;
    temporary.write_all(bytes).map_err(|e| e.to_string())?;
    temporary
        .as_file()
        .set_permissions(fs::Permissions::from_mode(mode))
        .map_err(|e| e.to_string())?;
    temporary.persist(path).map_err(|e| e.to_string())?;
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e61587603970e50bee6c924cf0bf9495f275d671e98bd2bc462bc11f1353b8ca Read .git metadata and supply native SourceObservation to checkout.
fn source(root: &Path, environment: &Environment) -> Result<SourceObservation, String> {
    let metadata = fs::symlink_metadata(root.join(".git")).map_err(|e| e.to_string())?;
    match checkout(metadata.is_dir(), || {
        let observed = source::observe(root, environment);
        let dirty = observed.dirty;
        let error = observed.error.is_some();
        (observed, dirty, error)
    }) {
        Checkout::Linked => Err("shared startup requires a primary checkout".into()),
        Checkout::Unclean(observed, _, _) => Err(format!(
            "shared startup requires clean source: {observed:?}"
        )),
        Checkout::Clean(observed) => Ok(observed),
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a62c0e789eac8c78612f6b3d2b446ee5c7150e49a08c03d1dedbad39363e52b5 Enumerate both native stdout and stderr descriptors from each operation record.
fn streams(report: &Report) -> impl Iterator<Item = &crate::execution::Stream> {
    report
        .operations
        .iter()
        .flat_map(|row| [&row.stdout, &row.stderr])
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c68e47db8141f86978cc3957933a80c21d59abe1ac712d7da35454cee43397c Encode the shared-startup provenance field and the digest of the original JSON bytes.
fn imported(original: &[u8], binding: &str) -> Result<Vec<u8>, String> {
    let mut value: Value = decode(original)?;
    value["provenance"] =
        json!({"kind":"shared-startup", "binding":binding, "report_sha256":sha256(original)});
    encode(&value)
}

#[cfg(not(verus_keep_ghost))]
impl Shared {
    /// 全部配置和目的地先预检；不选择工具链或建立缓存目录。
    // verus-boundary 36f5c5faa37b9f5ba44d765f9a7df10d16c80d06cb94063cba2b0e9291e0debb Decode startup JSON and profile files, passing sizes, transfer path and map keys to registration_ready, isolated_transfer and declared_profiles.
    pub fn read(root: &Path, config: &str, native: &NativePlatform) -> Result<Self, String> {
        let raw = profile::read(root, config, b".chrono-harness/ci/")?;
        let registration: Registration = decode(&raw)?;
        registration_ready(
            &registration.schema,
            registration.profiles.len(),
            registration.consumers.len(),
        )?;
        let directory = registration
            .directory
            .strip_suffix('/')
            .ok_or("startup directory requires trailing slash")?;
        let transfer = profile::path(root, directory, b".chrono-harness/")?;
        if !isolated_transfer(directory.as_bytes()) {
            return Err("startup transfer overlaps source, cache, tools or evidence".into());
        }
        let mut profiles = BTreeMap::new();
        let mut destinations = BTreeSet::new();
        let mut reports = BTreeSet::new();
        for (name, entry) in &registration.profiles {
            if !policy::startup_name(name.as_bytes()) {
                return Err("invalid startup profile name".into());
            }
            let bytes = profile::read(root, &entry.config, b".chrono-harness/ci/")?;
            let parsed = Profile::decode(root, &bytes)?;
            if parsed.install.is_empty() {
                return Err("startup profile must install declared tools".into());
            }
            if !reports.insert(parsed.report_destination(root)?) {
                return Err("startup profiles must have separate reports".into());
            }
            for installed in &parsed.install {
                if !destinations.insert(installed.destination.clone()) {
                    return Err("startup profiles must have separate tools".into());
                }
            }
            let producer = Producer::read(&entry.config, native, &|p| {
                profile::read(root, p, b".chrono-harness/")
            })?;
            profiles.insert(
                name.clone(),
                SelectedProfile {
                    config_sha256: sha256(&bytes),
                    producer,
                    raw: bytes,
                },
            );
        }
        let available = profiles.keys().cloned().collect();
        for selected in registration.consumers.values() {
            if !declared_profiles(selected, &available) {
                return Err("startup consumer requires explicit unique profiles".into());
            }
        }
        Ok(Self {
            config: config.into(),
            config_sha256: sha256(&raw),
            registration,
            profiles,
            transfer,
        })
    }

    // verus-boundary 166effd9d0205a146024652f72bebb39c91ea240f9e005fbd73aa2303fdd634e Pass the registered producer the native state reader for original stream validation.
    fn original(
        &self,
        name: &str,
        raw: &[u8],
        observed: &SourceObservation,
        storage: &Path,
    ) -> Result<Report, String> {
        self.profiles[name].producer.validate(raw, observed, &|p| {
            profile::read(storage, p, b".chrono-harness/state/")
        })
    }

    // verus-boundary 0df9a138c5e545c4804321f12cce2059ce250f14ee5f943e3aa688241a4fa828 Project native file and report fields into installation_lists in their original order.
    fn installations(&self, name: &str, report: &Report, files: &[File]) -> Result<(), String> {
        let expected = self.profiles[name]
            .producer
            .profile
            .install
            .iter()
            .map(|i| i.destination.clone())
            .collect();
        let actual = files.iter().map(|i| i.destination.clone()).collect();
        let reported = report.installed.iter().map(|i| i.path.clone()).collect();
        let hashes = files.iter().map(|i| i.sha256.clone()).collect();
        let installed = report.installed.iter().map(|i| i.sha256.clone()).collect();
        installation_lists(&expected, &actual, &reported, &hashes, &installed).map_err(String::from)
    }

    // verus-boundary babdf44d2b54d5f194458e767dee3b0f254bcd32a7fe88b0f9825cd77ea4b676 Execute the configured native entrypoint and pass the decoded process exit to producer_outcome.
    fn build_profile(
        &self,
        root: &Path,
        name: &str,
        config: &str,
        environment: &Environment,
    ) -> Result<(), BuildFailure> {
        let profile = &self.profiles[name].producer.profile;
        let tool = &profile.entrypoint.tool;
        let selected = profile.tools.get(tool).unwrap_or(tool);
        let search = environment
            .get(std::ffi::OsStr::new("PATH"))
            .map(|value| value.to_str().ok_or("non UTF-8 PATH"))
            .transpose()?;
        let program = resolve_program(root, selected, search)?;
        let script = profile::path(root, &profile.entrypoint.script, b".chrono-harness/ci/")?;
        let status = bindings::command(root, &program, &[], environment)?
            .arg(script)
            .arg(root)
            .arg(config)
            .status()
            .map_err(|error| error.to_string())?;
        use std::os::unix::process::ExitStatusExt;
        let exit = policy::process_exit(status.code(), status.signal());
        producer_outcome(exit, || format!("startup producer {name} failed: {status}"))
    }

    // verus-boundary 32d29dc1ad1de09351b293eba49618ad5a1138a12b39becc2fc1f4f93fec99ef Export original streams, modes and reports in a temporary directory and wire retain, rename and GitHub output into publish_export.
    pub fn produce(
        &self,
        root: &Path,
        environment: &Environment,
        native: &NativePlatform,
    ) -> Result<(), BuildFailure> {
        let observed = source(root, environment)?;
        if self.transfer.exists() {
            return Err("startup transfer already exists".into());
        }
        for (name, entry) in &self.registration.profiles {
            if entry.build {
                self.build_profile(root, name, &entry.config, environment)?;
            }
        }
        if !policy::observation_matches(&observed, &source(root, environment)?) {
            return Err("startup source changed during production".into());
        }
        let state = profile::path(root, ".chrono-harness/state", b".chrono-harness/")?;
        fs::create_dir_all(&state).map_err(|e| e.to_string())?;
        let temporary = tempfile::Builder::new()
            .prefix("startup-export-")
            .tempdir_in(state)
            .map_err(|e| e.to_string())?;
        let staging = temporary.path().join("artifact");
        fs::create_dir(&staging).map_err(|e| e.to_string())?;
        let mut profiles = BTreeMap::new();
        let mut index = 0;
        for (name, selected) in &self.profiles {
            let profile = &selected.producer.profile;
            let raw = fs::read(profile.report_destination(root)?).map_err(|e| e.to_string())?;
            let report = self.original(name, &raw, &observed, root)?;
            let report_path = format!("reports/{name}.json");
            write_new(&staging.join(&report_path), &raw)?;
            for descriptor in streams(&report) {
                let target = profile::path(&staging, &descriptor.path, b".chrono-harness/state/")?;
                write_new(
                    &target,
                    &profile::read(root, &descriptor.path, b".chrono-harness/state/")?,
                )?;
            }
            let mut files = Vec::new();
            for installed in &profile.install {
                let target = profile::path(root, &installed.destination, b".chrono-harness/bin/")?;
                let bytes = fs::read(&target).map_err(|e| e.to_string())?;
                let mode = fs::metadata(&target)
                    .map_err(|e| e.to_string())?
                    .permissions()
                    .mode()
                    & 0o777;
                if !policy::startup_mode(mode) {
                    return Err("startup file mode is invalid".into());
                }
                let path = format!("tools/{index}");
                index += 1;
                write_new(&staging.join(&path), &bytes)?;
                files.push(File {
                    path,
                    destination: installed.destination.clone(),
                    sha256: sha256(&bytes),
                    size: bytes.len() as u64,
                    mode,
                });
            }
            self.installations(name, &report, &files)?;
            profiles.insert(
                name.clone(),
                ArtifactProfile {
                    config: self.registration.profiles[name].config.clone(),
                    config_sha256: selected.config_sha256.clone(),
                    report: Reference {
                        path: report_path,
                        sha256: sha256(&raw),
                    },
                    files,
                },
            );
        }
        let manifest = Manifest {
            schema: "chrono-host-startup-artifact/v1".into(),
            source: observed,
            platform: NativePlatform {
                system: native.system.clone(),
                machine: native.machine.clone(),
            },
            config: self.config.clone(),
            config_sha256: self.config_sha256.clone(),
            profiles,
        };
        let raw = encode(&manifest)?;
        write_new(&staging.join("manifest.json"), &raw)?;
        let unchanged = policy::observation_matches(&manifest.source, &source(root, environment)?);
        let binding = sha256(&raw);
        publish_export(
            unchanged,
            || "startup source changed before publication".to_string(),
            || {
                let original = profile::path(
                    root,
                    &format!(".chrono-harness/state/startup-originals/manifest-{binding}.json"),
                    b".chrono-harness/state/",
                )?;
                retain(&original, &raw)
            },
            || {
                fs::create_dir_all(self.transfer.parent().ok_or("missing transfer parent")?)
                    .map_err(|e| e.to_string())?;
                fs::rename(staging, &self.transfer).map_err(|e| e.to_string())
            },
            || {
                let output = environment
                    .get(OsStr::new("GITHUB_OUTPUT"))
                    .ok_or("missing GITHUB_OUTPUT")?;
                fs::OpenOptions::new()
                    .append(true)
                    .create(true)
                    .open(output)
                    .and_then(|mut f| writeln!(f, "binding={binding}"))
                    .map_err(|e| e.to_string())
            },
        )?;
        Ok(())
    }

    // verus-boundary 9f0b687cc7cdb71cdcaaa9282c8b3e0eb0836cd365d3b7e42817a3d913cdfdb7 Decode the manifest and supply native source, platform, file and uniqueness observations to manifest_admission, installation_lists and startup_tool.
    fn validate(
        &self,
        root: &Path,
        environment: &Environment,
        native: &NativePlatform,
        binding: &str,
    ) -> Result<Validated, String> {
        let observed = source(root, environment)?;
        if !crate::verified_bindings::valid_sha256(binding.as_bytes()) {
            return Err("missing or invalid startup producer binding".into());
        }
        let raw = profile::read(&self.transfer, "manifest.json", b"")?;
        if !policy::startup_schema(&sha256(&raw), binding) {
            return Err("startup manifest differs from producer binding".into());
        }
        let manifest: Manifest = decode(&raw)?;
        let names = manifest.profiles.keys().cloned().collect();
        let expected_names = self.profiles.keys().cloned().collect();
        manifest_admission(
            &manifest.schema,
            &manifest.config,
            &self.config,
            &manifest.config_sha256,
            &self.config_sha256,
            policy::observation_matches(&manifest.source, &observed),
            policy::platform_matches(Some(&manifest.platform), native),
            &names,
            &expected_names,
        )?;
        let mut seen = BTreeSet::new();
        let mut payloads = BTreeMap::new();
        let mut originals = BTreeMap::new();
        let mut reports = BTreeMap::new();
        for (name, selected) in &self.profiles {
            let entry = &manifest.profiles[name];
            if !policy::startup_schema(&entry.config, &self.registration.profiles[name].config)
                || !policy::startup_schema(&entry.config_sha256, &selected.config_sha256)
                || !seen.insert(entry.report.path.clone())
            {
                return Err("startup profile differs".into());
            }
            let original = profile::read(&self.transfer, &entry.report.path, b"reports/")?;
            if !policy::startup_schema(&sha256(&original), &entry.report.sha256) {
                return Err("startup original report differs".into());
            }
            let report = self.original(name, &original, &observed, &self.transfer)?;
            self.installations(name, &report, &entry.files)?;
            for descriptor in streams(&report) {
                if !seen.insert(descriptor.path.clone()) {
                    return Err("duplicate startup original stream".into());
                }
            }
            for item in &entry.files {
                let data = profile::read(&self.transfer, &item.path, b"tools/")?;
                if !startup_tool(
                    seen.insert(item.path.clone()),
                    &sha256(&data),
                    &item.sha256,
                    data.len() as u64,
                    item.size,
                    item.mode,
                ) {
                    return Err("startup tool bytes or metadata differ".into());
                }
                payloads.insert(item.destination.clone(), data);
            }
            reports.insert(name.clone(), report);
            originals.insert(name.clone(), original);
        }
        Ok(Validated {
            manifest,
            payloads,
            originals,
            reports,
        })
    }

    // verus-boundary c7d07289a3775cd48cbd2839bfe464b682058369361d3a95a2248f715faf3b4b Read SDK registry, version fields and executable JSON for consumer_sdk.
    fn local_sdk(
        &self,
        root: &Path,
        environment: &Environment,
        native: &NativePlatform,
        name: &str,
        original: &Report,
    ) -> Result<Vec<Executable>, BuildFailure> {
        let selected = &self.profiles[name];
        let profile = &selected.producer.profile;
        let registry = profile::read(
            root,
            &profile.tool_bindings_registry,
            b".chrono-harness/ci/",
        )?;
        let selected =
            environment::select(root, &selected.raw, native, Some(&registry), environment)?;
        Ok(consumer_sdk(
            original.versions.len(),
            &selected.versions.cargo,
            &selected.versions.rustc,
            (
                original.versions.get("cargo").map(String::as_str),
                original.versions.get("rustc").map(String::as_str),
            ),
            selected.bindings.map(|b| vec![b.cargo, b.rustc]),
            || {
                serde_json::from_value(
                    original
                        .executables
                        .clone()
                        .ok_or("startup producer executable bindings are missing")?,
                )
                .map_err(|e| e.to_string())
            },
        )?)
    }

    // verus-boundary f45404858718e851c259854b1c1d5db595cdccedb76d7db573133b0ce4c48572 Prepare native paths, SDK and stream inputs, supply ordered replace operations and the encoded installation receipt to install_writes.
    pub fn install(
        &self,
        root: &Path,
        environment: &Environment,
        native: &NativePlatform,
        consumer: &str,
    ) -> Result<(), BuildFailure> {
        let selected = self
            .registration
            .consumers
            .get(consumer)
            .ok_or("unknown startup consumer")?;
        let binding = environment
            .get(OsStr::new("CHRONO_STARTUP_BINDING"))
            .and_then(|s| s.to_str())
            .ok_or("missing startup producer binding")?;
        let validated = self.validate(root, environment, native, binding)?;
        let result_path = profile::path(root, INSTALL, b".chrono-harness/state/")?;
        if result_path.exists() {
            return Err("startup installation already has a result".into());
        }
        let mut writes = Vec::new();
        for name in selected {
            for item in &validated.manifest.profiles[name].files {
                writes.push((
                    profile::path(root, &item.destination, b".chrono-harness/bin/")?,
                    validated.payloads[&item.destination].clone(),
                    item.mode,
                ));
            }
            writes.push((
                self.profiles[name]
                    .producer
                    .profile
                    .report_destination(root)?,
                imported(&validated.originals[name], binding)?,
                0o644,
            ));
            writes.push((
                profile::path(
                    root,
                    &format!(".chrono-harness/state/startup-originals/{name}.json"),
                    b".chrono-harness/state/",
                )?,
                validated.originals[name].clone(),
                0o644,
            ));
            for descriptor in streams(&validated.reports[name]) {
                let target = profile::path(root, &descriptor.path, b".chrono-harness/state/")?;
                let bytes =
                    profile::read(&self.transfer, &descriptor.path, b".chrono-harness/state/")?;
                if !original_matches(
                    existing_original(&target)
                        .as_ref()
                        .map(|value| value.as_deref())
                        .map_err(ToString::to_string),
                    &bytes,
                )? {
                    return Err("startup original process stream collision".into());
                }
                writes.push((target, bytes, 0o644));
            }
        }
        for (target, _, _) in &writes {
            if target.exists() && !target.is_file() {
                return Err("startup destination is not a file".into());
            }
        }
        let mut local_executables = BTreeMap::new();
        for name in selected {
            local_executables.insert(
                name.clone(),
                self.local_sdk(root, environment, native, name, &validated.reports[name])?,
            );
        }
        install_writes(
            policy::observation_matches(&validated.manifest.source, &source(root, environment)?),
            writes.len(),
            &mut NativeSteps(|index: usize| {
                let (target, bytes, mode) = &writes[index];
                replace(target, bytes, *mode)
            }),
            || {
                replace(
                    &result_path,
                    &encode(&Installation {
                        schema: "chrono-host-startup-install/v1".into(),
                        binding: binding.into(),
                        consumer: consumer.into(),
                        profiles: selected.clone(),
                        source: validated.manifest.source,
                        local_executables,
                    })?,
                    0o644,
                )
            },
        )?;
        Ok(())
    }

    // verus-boundary e3c23895540e0aa42d46f07eb1e36f66e26145e7cd47c5ddd0fe584493fe953f Supply filesystem reads, mode, digest, provenance JSON and SDK records to verify_installation and its indexed checks.
    pub fn verify(
        &self,
        root: &Path,
        environment: &Environment,
        native: &NativePlatform,
        name: &str,
    ) -> Result<(), BuildFailure> {
        let result: Installation =
            decode(&profile::read(root, INSTALL, b".chrono-harness/state/")?)?;
        let expected = self
            .registration
            .consumers
            .get(&result.consumer)
            .ok_or("unknown installed startup consumer")?;
        installed_profile(
            &result.schema,
            expected,
            &result.profiles,
            &vec![name.into()],
        )?;
        let validated = self.validate(root, environment, native, &result.binding)?;
        let report = &validated.reports[name];
        let files = &validated.manifest.profiles[name].files;
        let mut descriptors = streams(report);
        verify_installation(
            policy::observation_matches(&result.source, &validated.manifest.source),
            files.len(),
            &mut NativeSteps(|index: usize| {
                let item = &files[index];
                let target = profile::path(root, &item.destination, b".chrono-harness/bin/")?;
                let bytes = fs::read(&target).map_err(|e| e.to_string())?;
                require_tool(
                    installed_tool(
                        &sha256(&bytes),
                        &item.sha256,
                        bytes.len() as u64,
                        item.size,
                        || {
                            fs::metadata(&target)
                                .map(|m| m.permissions().mode() & 0o777)
                                .map_err(|e| e.to_string())
                        },
                        item.mode,
                    ),
                    || format!("installed startup tool differs: {}", item.destination),
                )?;
                Ok(())
            }),
            || {
                let path = self.profiles[name]
                    .producer
                    .profile
                    .report_destination(root)?;
                let observed = fs::read(path).map_err(|e| e.to_string())?;
                Ok((
                    observed,
                    imported(&validated.originals[name], &result.binding)?,
                ))
            },
            streams(report).count(),
            &mut NativeSteps(|_| {
                let descriptor = descriptors.next().ok_or("missing startup stream")?;
                let bytes = profile::read(root, &descriptor.path, b".chrono-harness/state/")?;
                installed_stream(
                    &sha256(&bytes),
                    &descriptor.sha256,
                    bytes.len() as u64,
                    descriptor.size,
                )?;
                Ok(())
            }),
            || {
                let local = self.local_sdk(root, environment, native, name, report)?;
                installed_sdk(&local, result.local_executables.get(name))?;
                Ok(())
            },
        )?;
        Ok(())
    }
}
