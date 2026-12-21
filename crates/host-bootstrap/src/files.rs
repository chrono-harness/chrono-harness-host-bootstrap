//! Bootstrap stream and executable identities use the original file bytes.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
spec fn allowed_at(path: Seq<u8>, i: int) -> bool {
    &&& path[i] != 0 && path[i] != 10 && path[i] != 13 && path[i] != 92
    &&& !(path[i] == 46 && (i == 0 || path[i - 1] == 47)
        && i + 1 < path.len() && path[i + 1] == 46
        && (i + 2 == path.len() || path[i + 2] == 47))
}

/// A leading current directory is not a wire path. Interior dots and repeated
/// separators are left to Path::components, but a parent is never admissible.
fn wire_path(path: &[u8]) -> (accepted: bool)
    ensures accepted == (path.len() > 0 && path[0] != 47
        && !(path[0] == 46 && (path.len() == 1 || path[1] == 47))
        && forall|i: int| 0 <= i < path.len() ==> #[trigger] allowed_at(path@, i)),
{
    if path.len() == 0 || path[0] == 47
        || (path[0] == 46 && (path.len() == 1 || path[1] == 47)) { return false; }
    let mut i = 0usize;
    while i < path.len()
        invariant i <= path.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] allowed_at(path@, j),
        decreases path.len() - i,
    {
        let byte = path[i];
        if byte == 0 || byte == 10 || byte == 13 || byte == 92
            || (byte == 46 && (i == 0 || path[i-1] == 47)
                && i + 1 < path.len() && path[i+1] == 46
                && (i + 2 == path.len() || path[i+2] == 47)) {
            assert(!allowed_at(path@, i as int));
            return false;
        }
        assert(allowed_at(path@, i as int));
        i += 1;
    }
    true
}

/// An observation may advance once or finish with the first result.
pub(crate) enum Visit<S, T> { Next(S), Stop(T) }

#[verifier::prophetic]
pub(crate) open spec fn advanced<S, T, F: Fn(S) -> Visit<S, T>>(start: S, at: S, visit: F, count: nat) -> bool
    decreases count,
{
    if count == 0 {
        at == start
    } else {
        exists|prior: S| advanced(start, prior, visit, (count - 1) as nat)
            && #[trigger] visit.ensures((prior,), Visit::Next(at))
    }
}

/// Exhaustion requires every step. An early return follows only advancing steps.
pub(crate) fn visit_until<S, T, F: Fn(S) -> Visit<S, T>>(start: S, count: usize, visit: F)
    -> (result: Visit<S, T>)
    requires forall|s: S| visit.requires((s,)),
    ensures match result {
        Visit::Next(end) => advanced(start, end, visit, count as nat),
        Visit::Stop(value) => exists|i: nat, prior: S| i < count
            && #[trigger] advanced(start, prior, visit, i)
            && visit.ensures((prior,), Visit::Stop(value)),
    },
{
    let mut state = start;
    let mut i = 0usize;
    while i < count
        invariant i <= count, advanced(start, state, visit, i as nat),
            forall|s: S| visit.requires((s,)),
        decreases count - i,
    {
        match visit(state) {
            Visit::Next(next) => {
                assert(advanced(start, next, visit, (i + 1) as nat));
                state = next;
            }
            Visit::Stop(value) => { return Visit::Stop(value); }
        }
        i += 1;
    }
    Visit::Next(state)
}

pub(crate) fn physical<T>(value: T, regular_file: bool) -> (result: Option<T>)
    ensures result == if regular_file { Some(value) } else { None },
{
    if regular_file { Some(value) } else { None }
}

fn file_candidate<S, P>(remaining: S, file: P, regular: bool) -> (step: Visit<S, P>)
    ensures step == if regular { Visit::Stop(file) } else { Visit::Next(remaining) },
{
    if regular { Visit::Stop(file) } else { Visit::Next(remaining) }
}

enum PrefixError<S, E> { Link(S), Io(E) }

fn prefix<S, E>(next: S, status: Result<bool, (bool, E)>) -> (step: Visit<S, PrefixError<S,E>>)
    ensures step == match status {
        Ok(true) => Visit::Stop(PrefixError::Link(next)),
        Err((false, e)) => Visit::Stop(PrefixError::Io(e)),
        _ => Visit::Next(next),
    },
{
    match status {
        Ok(true) => Visit::Stop(PrefixError::Link(next)),
        Err((false, e)) => Visit::Stop(PrefixError::Io(e)),
        _ => Visit::Next(next),
    }
}

fn program_path(bytes: &[u8]) -> (direct: bool)
    ensures direct == (exists|i: int| 0 <= i < bytes.len() && bytes[i] == 47),
{
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==> bytes[j] != 47,
        decreases bytes.len() - i,
    {
        if bytes[i] == 47 { return true; }
        i += 1;
    }
    false
}

pub fn transfer_chunk<T, E, W, H>(read: Result<usize,E>, hash:T, write:W, update:H)
    -> (out:Result<(T,usize),E>)
    where W:FnOnce(usize)->Result<(),E>, H:FnOnce(T,usize)->T,
    requires forall|n:usize| write.requires((n,)) && update.requires((hash,n)),
    ensures match read {
        Err(e) => out == Err(e),
        Ok(n) => if n == 0 { out == Ok((hash,0usize)) } else {
            match out {
                Ok((next,size)) => size == n && write.ensures((n,),Ok::<(),E>(()))
                    && update.ensures((hash,n),next),
                Err(e) => write.ensures((n,),Err::<(),E>(e)),
            }
        },
    },
{
    let n = read?;
    if n == 0 { return Ok((hash,0)); }
    write(n)?;
    Ok((update(hash,n),n))
}

pub fn lookup<T,E,D:FnOnce()->Result<T,E>,S:FnOnce()->Result<T,E>>(program:&[u8], direct:D, search:S)
    -> (result:Result<T,E>)
    requires direct.requires(()), search.requires(()),
    ensures if exists|i:int| 0 <= i < program.len() && program[i] == 47 {
        direct.ensures((),result)
    } else { search.ensures((),result) },
{
    if program_path(program) { direct() } else { search() }
}

fn selected_file<S,T,E,F:FnOnce()->E>(result:Visit<S,T>, missing:F) -> (out:Result<T,E>)
    requires missing.requires(()),
    ensures match result {
        Visit::Stop(file) => out == Ok(file),
        Visit::Next(_) => out.is_err() && missing.ensures((),out->Err_0),
    },
{
    match result {
        Visit::Stop(file) => Ok(file),
        Visit::Next(_) => Err(missing()),
    }
}

fn prefix_result<P,S,E>(result:Visit<(P,S),PrefixError<(P,S),E>>) -> (out:Result<P,PrefixError<P,E>>)
    ensures out == match result {
        Visit::Next((path,_)) => Ok(path),
        Visit::Stop(PrefixError::Io(e)) => Err(PrefixError::Io(e)),
        Visit::Stop(PrefixError::Link((path,_))) => Err(PrefixError::Link(path)),
    },
{
    match result {
        Visit::Next((path,_)) => Ok(path),
        Visit::Stop(PrefixError::Io(e)) => Err(PrefixError::Io(e)),
        Visit::Stop(PrefixError::Link((path,_))) => Err(PrefixError::Link(path)),
    }
}

fn wire_result<E,F:FnOnce()->E>(path:&[u8], invalid:F) -> (out:Result<(),E>)
    requires invalid.requires(()),
    ensures out.is_ok() == (path.len() > 0 && path[0] != 47
        && !(path[0] == 46 && (path.len() == 1 || path[1] == 47))
        && forall|i: int| 0 <= i < path.len() ==> #[trigger] allowed_at(path@, i)),
        out.is_err() ==> invalid.ensures((),out->Err_0),
{
    if wire_path(path) { Ok(()) } else { Err(invalid()) }
}

/// Each successful nonempty read must have been written and hashed before
/// its length is included. The native transfer supplies those observations.
#[verifier::prophetic]
spec fn transferred<S, E, F: Fn(S) -> Result<(S, u64), E>>(
    start: S, at: S, transfer: F, size: nat,
) -> bool
    decreases size,
{
    if size == 0 {
        at == start
    } else {
        exists|prior: S, n: u64| 0 < n <= size
            && transferred(start, prior, transfer, (size - n) as nat)
            && #[trigger] transfer.ensures((prior,), Ok::<(S, u64), E>((at, n)))
    }
}

enum CopyError<E> { Transfer(E), Overflow }

fn copy_stream<S, E, F: Fn(S) -> Result<(S, u64), E>>(start: S, transfer: F)
    -> (out: Result<(S, u64), CopyError<E>>)
    requires forall|s: S| transfer.requires((s,)),
    ensures match out {
        Ok((end, total)) => exists|prior: S| transferred(start, prior, transfer, total as nat)
            && #[trigger] transfer.ensures((prior,), Ok::<(S, u64), E>((end, 0u64))),
        Err(CopyError::Transfer(error)) => exists|size: nat, prior: S|
            size <= u64::MAX && #[trigger] transferred(start, prior, transfer, size)
            && transfer.ensures((prior,), Err::<(S, u64), E>(error)),
        Err(CopyError::Overflow) => exists|size: nat, prior: S, after: S, n: u64|
            size <= u64::MAX && size + n > u64::MAX
            && #[trigger] transferred(start, prior, transfer, size)
            && #[trigger] transfer.ensures((prior,), Ok::<(S, u64), E>((after, n))),
    },
{
    let mut state = start;
    let mut total = 0u64;
    loop
        invariant transferred(start, state, transfer, total as nat),
            forall|s: S| transfer.requires((s,)),
        decreases u64::MAX - total,
    {
        let (next, n) = match transfer(state) {
            Ok(pair) => pair,
            Err(error) => return Err(CopyError::Transfer(error)),
        };
        if n == 0 { return Ok((next, total)); }
        match add_stream_bytes(total, n) {
            None => return Err(CopyError::Overflow),
            Some(size) => {
                assert(transferred(start, next, transfer, size as nat));
                total = size;
                state = next;
            }
        }
    }
}

/// Count exactly the bytes written to the output and incorporated into SHA-256.
pub fn add_stream_bytes(total: u64, read: u64) -> (next: Option<u64>)
    ensures match next {
        Some(n) => n as int == total as int + read,
        None => total as int + read > u64::MAX,
    },
{
    if read <= u64::MAX - total { Some(total + read) } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 291f940c1be70b57fa6b3bd78132e39a902fa0a6154a6c3c2efaf4586e0fad6e Encode the digest produced by the native sha2 and hex libraries.
pub fn sha256(data: &[u8]) -> String {
    hex::encode(Sha256::digest(data))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary fa849eebfc909d188a845856768f80f1d6c8e4a93f29a9d2bf626ee4fb71e958 Read and write native streams and update sha2 through transfer_chunk inside copy_stream.
pub fn copy_hashed(mut input: impl Read, mut output: impl Write) -> Result<(String, u64), String> {
    let mut buffer = [0u8; 65536];
    let initial = (&mut input, &mut output, &mut buffer[..], Sha256::new());
    let ((_, _, _, hash), total) = copy_stream(initial, |(reader, writer, bytes, hash)| {
        let (hash, n) = transfer_chunk(
            reader.read(bytes).map_err(|e| e.to_string()),
            hash,
            |n| writer.write_all(&bytes[..n]).map_err(|e| e.to_string()),
            |mut hash, n| {
                hash.update(&bytes[..n]);
                hash
            },
        )?;
        Ok::<_, String>(((reader, writer, bytes, hash), n as u64))
    })
    .map_err(|failure| match failure {
        CopyError::Transfer(error) => error,
        CopyError::Overflow => "stream size overflow".to_string(),
    })?;
    Ok((hex::encode(hash.finalize()), total))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6137fa2fbb2446350bae3ec643fee8f516843249811f547e92db2166c97c8117 Open the file and supply its bytes to copy_hashed with an OS sink.
pub fn file_identity(path: &Path) -> Result<(String, u64), String> {
    copy_hashed(
        fs::File::open(path).map_err(|e| e.to_string())?,
        std::io::sink(),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 53e22599f5080a085279d88bc3c8484866d804147eb8a1ad688a31fc466d4970 Supply PATH directories and regular file probes to lookup, visit_until and selected_file.
pub fn resolve_program(
    root: &Path,
    program: &str,
    search: Option<&str>,
) -> Result<PathBuf, String> {
    let root = std::path::absolute(root).map_err(|e| e.to_string())?;
    let error = || format!("executable not found: {program}");
    lookup(
        program.as_bytes(),
        || {
            let candidate = root.join(program);
            let regular = candidate.is_file();
            physical(candidate, regular).ok_or_else(error)
        },
        || {
            let path = search
                .map(std::ffi::OsString::from)
                .or_else(|| std::env::var_os("PATH"))
                .ok_or("PATH is missing")?;
            let search = std::env::split_paths(&path);
            let selected = visit_until(search, std::env::split_paths(&path).count(), |mut dirs| {
                let dir = dirs.next().expect("counted PATH entry");
                let candidate = root.join(dir).join(program);
                let regular = candidate.is_file();
                file_candidate(dirs, candidate, regular)
            });
            selected_file(selected, error)
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4e5fe5eb896d2706ac471581e055922d7fa31121a480b21d8acd6dacd544e470 Read device and inode from symlink_metadata after physical admits the file.
pub fn identity(path: &Path) -> Result<String, String> {
    use std::os::unix::fs::MetadataExt;
    let metadata = fs::symlink_metadata(path)
        .map_err(|e| format!("ownership identity {}: {e}", path.display()))?;
    let regular = metadata.is_file();
    let metadata =
        physical(metadata, regular).ok_or("ownership lease must be a physical regular file")?;
    Ok(format!("{}:{}", metadata.dev(), metadata.ino()))
}

/// Check the runner wire's lexical relative path before using native host filesystem APIs.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c92aa7ddcc7cb4418487aff76ccbdcbdf2d0609934a7ca392312e7d63d58ed37 Render the wire_result rejection with the original path.
pub fn relative_path(relative: &str) -> Result<(), String> {
    wire_result(relative.as_bytes(), || {
        format!("invalid relative path: {relative:?}")
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e0e663dd2bf21e1bf50edeb23eeef2bddd0f2049b710b23669cc61a80d3e0e70 Pass OS components and symlink_metadata to visit_until and prefix, then format prefix_result errors.
pub fn checked_path(root: &Path, relative: &str) -> Result<PathBuf, String> {
    relative_path(relative)?;
    let parts = Path::new(relative).components();
    let count = parts.clone().count();
    let walked = visit_until((root.to_owned(), parts), count, |(mut path, mut rest)| {
        path.push(rest.next().expect("counted path component"));
        let status = fs::symlink_metadata(&path)
            .map(|m| m.file_type().is_symlink())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e));
        prefix((path, rest), status)
    });
    prefix_result(walked).map_err(|error| match error {
        PrefixError::Link(path) => format!("symlink path is not allowed: {}", path.display()),
        PrefixError::Io(error) => error.to_string(),
    })
}
