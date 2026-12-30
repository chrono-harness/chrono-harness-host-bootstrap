//! 固定归档的本地复用；摘要来自现役声明，网络与进程仍用已有工具。
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{archive_matches, byte_prefix, process_exit, valid_sha256};
#[cfg(not(verus_keep_ghost))]
use crate::{
    bindings::{self, Environment},
    construction::BuildFailure,
    files::file_identity,
    profile,
};
#[cfg(not(verus_keep_ghost))]
use serde::Serialize;
#[cfg(not(verus_keep_ghost))]
use std::{fs, io, os::unix::process::ExitStatusExt, path::Path};

verus! {
pub fn archive_record<'a>(record:Option<(&'a str,&'a str)>,url:&[u8])
    -> (out:Result<(&'a str,&'a str),&'static str>)
    ensures match record {
        None=>out==Err("archive checksum requires one SHA256 and path record"),
        Some((hash,path))=>if vstd::utf8::encode_utf8(hash@).len()==64
            && (forall|i:int| 0<=i<64 ==> hash_byte(vstd::utf8::encode_utf8(hash@)[i]))
            && b"https://"@.len()<=url.len()
            && (forall|i:int| 0<=i<b"https://"@.len() ==> url@[i]==b"https://"@[i]) {
                out==Ok((hash,path))
            } else {out==Err("invalid archive checksum or HTTPS URL")},
    },
{
    let pair=match record {
        None=>return Err("archive checksum requires one SHA256 and path record"),
        Some(pair)=>pair,
    };
    if !valid_declaration(pair.0.as_bytes(),url,b"https://") {
        return Err("invalid archive checksum or HTTPS URL");
    }
    Ok(pair)
}

pub fn observe_archive<T,E,F:FnOnce()->Result<T,E>>(metadata:Result<(),(bool,E)>,read:F)
    -> (out:Result<Option<T>,E>)
    requires read.requires(()),
    ensures match metadata {
        Err((absent,e))=>if absent {out==Ok(None)} else {out==Err(e)},
        Ok(())=>match out {
            Ok(Some(value))=>read.ensures((),Ok::<T,E>(value)),
            Ok(None)=>false,
            Err(e)=>read.ensures((),Err::<T,E>(e)),
        },
    },
{
    match metadata {
        Err((true,_))=>Ok(None),
        Err((false,e))=>Err(e),
        Ok(())=>Ok(Some(read()?)),
    }
}


pub fn obtain<T,E,F:FnOnce()->Result<T,E>,G:FnOnce()->Result<T,E>>(cached:Result<bool,E>,reuse:F,fetch:G)
    -> (out:Result<T,E>)
    requires reuse.requires(()),fetch.requires(()),
    ensures match cached {
        Err(e)=>out==Err(e), Ok(true)=>reuse.ensures((),out),Ok(false)=>fetch.ensures((),out),
    },
{
    if cached? {reuse()} else {fetch()}
}

const CHECKSUM_ERROR: &str = "downloaded archive checksum mismatch";

pub fn publish_archive<E,H,W>(success:bool, failure:E, expected:&[u8], hash:H, persist:W, mismatch:E)
    -> (out:Result<String,E>)
    where H:FnOnce()->Result<String,E>, W:FnOnce()->Result<(),E>,
    requires hash.requires(()),persist.requires(()),
    ensures if !success { out == Err(failure) }
        else { (out.is_err() && hash.ensures((),out)) ||
            exists|digest:String| #[trigger] hash.ensures((),Ok::<String,E>(digest)) &&
                if expected.len()==64 && (forall|i:int| 0<=i<expected.len() ==> hash_byte(expected@[i]))
                    && vstd::utf8::encode_utf8(digest@)==expected@ {
                    match out { Ok(text)=>text==digest && persist.ensures((),Ok::<(),E>(())),
                        Err(e)=>persist.ensures((),Err::<(),E>(e)) }
                } else { out == Err(mismatch) }
        },
{
    if !success {return Err(failure);}
    let digest=hash()?;
    if check_download(digest.as_str().as_bytes(),expected).is_err() { return Err(mismatch); }
    persist()?;
    Ok(digest)
}


pub fn cached_archive<E>(observed: Result<Option<&[u8]>, E>, expected: &[u8])
    -> (out: Result<bool, E>)
    ensures match observed {
        Err(error) => out == Err::<bool, E>(error),
        Ok(None) => out == Ok::<bool, E>(false),
        Ok(Some(digest)) => out == Ok::<bool, E>(expected@.len() == 64
            && (forall|i: int| 0 <= i < expected@.len() ==> hash_byte(expected@[i]))
            && digest@ == expected@),
    },
{
    match observed {
        Err(error) => Err(error),
        Ok(None) => Ok(false),
        Ok(Some(digest)) => Ok(archive_matches(digest, expected)),
    }
}

pub fn check_download(digest: &[u8], expected: &[u8]) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (expected@.len() == 64
        && (forall|i: int| 0 <= i < expected@.len() ==> hash_byte(expected@[i]))
        && digest@ == expected@),
        out.is_err() ==> out.unwrap_err()@ == "downloaded archive checksum mismatch"@,
{
    if archive_matches(digest, expected) {
        Ok(())
    } else {
        Err(CHECKSUM_ERROR)
    }
}

pub fn valid_declaration(expected: &[u8], url: &[u8], transport_prefix: &[u8]) -> (valid: bool)
    ensures valid == (expected@.len() == 64
        && (forall|i: int| 0 <= i < expected@.len() ==> hash_byte(expected@[i]))
        && transport_prefix@.len() <= url@.len()
        && (forall|i: int| 0 <= i < transport_prefix@.len() ==> url@[i] == transport_prefix@[i])),
{
    valid_sha256(expected) && byte_prefix(url, transport_prefix)
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize)]
pub struct Archive {
    pub status: &'static str,
    pub path: String,
    pub sha256: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 93dc6d0af3a0b20abe955d230f955e0341a748319045063465cb9c0568505c0a Decode the checksum line, observe filesystem and command results and supply digest and persistence operations to archive_record, observe_archive, obtain and publish_archive.
pub fn prepare(
    root: &Path,
    checksum: &str,
    curl: &Path,
    headers: &str,
    url: &str,
    environment: &Environment,
) -> Result<Archive, BuildFailure> {
    let declaration = profile::read(root, checksum, b".chrono-harness/ci/")?;
    let text = std::str::from_utf8(&declaration).map_err(|error| error.to_string())?;
    let (expected, archive) = archive_record(
        text.strip_suffix('\n').unwrap_or(text).split_once("  "),
        url.as_bytes(),
    )?;
    prepare_pinned(root, expected, archive, curl, headers, url, environment)
}

#[cfg(not(verus_keep_ghost))]
#[allow(clippy::too_many_arguments)]
// verus-boundary 4a18a1e1cd00169f8807fb8e45ceda651670c4e8b09aa3df60e58993c719ae50 Supply filesystem and curl observations to the existing cache checksum and publication decisions.
pub(crate) fn prepare_pinned(
    root: &Path,
    expected: &str,
    archive: &str,
    curl: &Path,
    headers: &str,
    url: &str,
    environment: &Environment,
) -> Result<Archive, BuildFailure> {
    archive_record(Some((expected, archive)), url.as_bytes())?;
    let destination = profile::path(root, archive, b".chrono-harness/cache/")?;
    let header_path = profile::path(root, headers, b".chrono-harness/state/")?;
    let existing = observe_archive(
        fs::symlink_metadata(&destination)
            .map(|_| ())
            .map_err(|e| (e.kind() == io::ErrorKind::NotFound, e.to_string())),
        || file_identity(&destination).map(|(digest, _)| digest),
    );
    let observed = existing
        .as_ref()
        .map(|digest| digest.as_deref().map(str::as_bytes));
    let cached =
        cached_archive(observed, expected.as_bytes()).map_err(|e| BuildFailure::from(e.clone()));
    obtain(
        cached,
        || {
            Ok(Archive {
                status: "cache-hit",
                path: archive.into(),
                sha256: expected.into(),
            })
        },
        || {
            let parent = destination.parent().ok_or("missing archive parent")?;
            fs::create_dir_all(parent).map_err(|error| error.to_string())?;
            fs::create_dir_all(header_path.parent().ok_or("missing headers parent")?)
                .map_err(|error| error.to_string())?;
            // 正式 profile 将 TMPDIR 交给已有可回收目录；保留包目录不收容中断残留。
            let temporary = tempfile::NamedTempFile::new().map_err(|error| error.to_string())?;
            let output = temporary
                .path()
                .to_str()
                .ok_or("non UTF-8 archive temporary path")?;
            let headers = header_path.to_str().ok_or("non UTF-8 headers path")?;
            let status = bindings::command(
                root,
                curl,
                &[
                    "--fail",
                    "--location",
                    "--silent",
                    "--show-error",
                    "--proto",
                    "=https",
                    "--tlsv1.2",
                    "--header",
                    "Accept: application/octet-stream",
                    "--dump-header",
                    headers,
                    "--output",
                    output,
                    url,
                ],
                environment,
            )?
            .status()
            .map_err(|error| error.to_string())?;
            let file = temporary.path().to_owned();
            let digest = publish_archive(
                status.success(),
                BuildFailure {
                    message: format!("archive download failed: {status}"),
                    exit_code: process_exit(status.code(), status.signal()),
                },
                expected.as_bytes(),
                || {
                    file_identity(&file)
                        .map(|v| v.0)
                        .map_err(BuildFailure::from)
                },
                || {
                    temporary
                        .persist(&destination)
                        .map(|_| ())
                        .map_err(|e| BuildFailure::from(e.to_string()))
                },
                BuildFailure::from(CHECKSUM_ERROR),
            )?;
            Ok(Archive {
                status: "downloaded",
                path: archive.into(),
                sha256: digest,
            })
        },
    )
}
