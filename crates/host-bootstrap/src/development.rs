//! Dispatch the host's development check from a fixed sequence of Git observations.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// A dirty tree terminates the query sequence before HEAD and base resolution.
pub fn revision_pair<T, G, H, B>(status: Result<String,String>, configured: Option<T>,
    git: G, head: H, base: B) -> (out: Result<Option<(String,String)>,String>)
    where H: FnOnce(G) -> (G, Result<String,String>),
          B: FnOnce(G, Baseline<T>, &String) -> Result<String,String>,
    requires head.requires((git,)),
        forall|g:G, mode:Baseline<T>, h:&String| base.requires((g,mode,h)),
    ensures match status {
        Err(e) => out == Err(e),
        Ok(s) => if s@.len() != 0 { out == Ok(None) } else {
            let mode = match configured { Some(b) => Baseline::Explicit(b), None => Baseline::MergeBase };
            exists|g:G, r:Result<String,String>| #[trigger] head.ensures((git,), (g,r)) &&
                match r {
                    Err(e) => out == Err(e),
                    Ok(h) => match out {
                        Err(e) => base.ensures((g,mode,&h),Err::<String,String>(e)),
                        Ok(Some((b,t))) => t == h && base.ensures((g,mode,&h),Ok::<String,String>(b)),
                        Ok(None) => false,
                    },
                }
        }
    },
{
    let Some(selected) = selection(status?.as_str(), configured) else { return Ok(None); };
    let (next, observed) = head(git);
    let revision = observed?;
    let ancestor = base(next, selected, &revision)?;
    Ok(Some((ancestor, revision)))
}

pub fn invoke_check<T,C,N,S>(command:C, choice:Option<(T,String,String)>, native:N, scoped:S) -> (out:C)
    where N:FnOnce(C, &'static str)->C, S:FnOnce(C, &'static str, T, String, String)->C,
    requires native.requires((command,"--native")),
        forall|p:T,a:String,b:String| scoped.requires((command,"--scoped",p,a,b)),
    ensures match choice {
        None => native.ensures((command,"--native"),out),
        Some((p,a,b)) => scoped.ensures((command,"--scoped",p,a,b),out),
    },
{
    match choice {
        None => native(command,"--native"),
        Some((path,base,head)) => scoped(command,"--scoped",path,base,head),
    }
}

pub fn runnable<F:FnOnce()->bool>(file:bool, access:F) -> (accepted:bool)
    requires access.requires(()),
    ensures if file { access.ensures((),accepted) } else { !accepted },
{ file && access() }

pub fn git_result<T,E,D:FnOnce()->Result<T,E>,F:FnOnce()->E>(success:bool, decode:D, failure:F)
    -> (out:Result<T,E>)
    requires decode.requires(()),failure.requires(()),
    ensures if success { decode.ensures((),out) } else { out.is_err() && failure.ensures((),out->Err_0) },
{
    if success { decode() } else { Err(failure()) }
}

pub fn find_runner<T,D:FnOnce()->Option<T>,S:FnOnce()->Option<T>>(empty:bool, explicit:bool, direct:D, search:S)
    -> (out:Option<T>)
    requires direct.requires(()),search.requires(()),
    ensures if empty { out.is_none() }
        else if explicit { direct.ensures((),out) } else { search.ensures((),out) },
{
    if empty { return None; }
    if explicit { direct() } else { search() }
}

pub fn dispatch<T,E,F:FnOnce()->Result<T,E>>(revisions:Result<Option<(String,String)>,E>,runner:F)
    -> (out:Result<Option<(T,String,String)>,E>)
    requires runner.requires(()),
    ensures match revisions {
        Err(e) => out == Err(e), Ok(None) => out == Ok(None),
        Ok(Some((base,head))) => match out {
            Ok(Some((path,a,b))) => a == base && b == head && runner.ensures((),Ok::<T,E>(path)),
            Err(e) => runner.ensures((),Err::<T,E>(e)),
            _ => false,
        }
    },
{
    match revisions? {
        None => Ok(None),
        Some((base,head)) => Ok(Some((runner()?,base,head))),
    }
}

pub fn encoding_failure(truncated:bool,byte:u8) -> (why:&'static str)
    ensures why@ == if truncated { "unexpected end of data"@ }
        else if byte < 194 || byte > 244 { "invalid start byte"@ }
        else { "invalid continuation byte"@ },
{
    if truncated { "unexpected end of data" }
    else if byte < 194 || byte > 244 { "invalid start byte" }
    else { "invalid continuation byte" }
}

#[derive(Debug,PartialEq,Eq)]
pub enum Termination<'a> { Code(i32), Signal(i32,&'a str), Unknown(i32) }

pub fn termination<'a>(code:Option<i32>,signal:Option<i32>,label:Option<&'a str>) -> (out:Termination<'a>)
    ensures out == match code {
        Some(c) => Termination::Code(c),
        None => {
            let raw = match signal {Some(s)=>s,None=>0i32};
            match label {Some(name)=>Termination::Signal(raw,name),None=>Termination::Unknown(raw)}
        },
    },
{
    if let Some(c)=code { return Termination::Code(c); }
    let raw=match signal {Some(s)=>s,None=>0i32};
    match label { Some(name)=>Termination::Signal(raw,name), None=>Termination::Unknown(raw) }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Escape { Slash, Newline, Return, Tab, Hex(u8), Literal }

pub fn escape_kind(value:u32, quote:u32, special:bool) -> (out: Escape)
    ensures out == if value == quote || value == 92 { Escape::Slash }
        else if value == 10 { Escape::Newline }
        else if value == 13 { Escape::Return }
        else if value == 9 { Escape::Tab }
        else if value != 32 && special {
            Escape::Hex(if value <= 255 { 2u8 } else if value <= 65535 { 4u8 } else { 8u8 })
        } else { Escape::Literal },
{
    if value == quote || value == 92 { Escape::Slash }
    else if value == 10 { Escape::Newline }
    else if value == 13 { Escape::Return }
    else if value == 9 { Escape::Tab }
    else if value != 32 && special { Escape::Hex(escape_width(value)) }
    else { Escape::Literal }
}

pub fn launch_message<T, F, Q>(message:String, code:Option<i32>, file:Option<T>, render:F, quote:Q)
    -> (out:String)
    where F:FnOnce(i32,&String)->String, Q:FnOnce(T)->String,
    requires forall|n:i32| render.requires((n,&message)),
        forall|p:T| quote.requires((p,)),
    ensures match code {
        None => out == message,
        Some(n) => exists|prefix:String| #[trigger] render.ensures((n,&message),prefix) &&
            match file {
                None => out == prefix,
                Some(p) => exists|suffix:String| #[trigger] quote.ensures((p,),suffix)
                    && out@ == prefix@ + ": "@ + suffix@,
            },
    },
{
    let Some(number) = code else { return message; };
    let mut text = render(number,&message);
    if let Some(path) = file {
        let suffix = quote(path);
        text.push_str(": ");
        text.push_str(suffix.as_str());
    }
    text
}

pub fn decoding_span(remaining:usize, length:Option<usize>, first:u8)
    -> (out:(usize, bool, &'static str))
    ensures out.0 == match length { Some(n) => n, None => remaining },
        out.1 == (out.0 == 1),
        out.2@ == if length.is_none() { "unexpected end of data"@ }
            else if first < 194 || first > 244 { "invalid start byte"@ }
            else { "invalid continuation byte"@ },
{
    let width = match length { Some(n) => n, None => remaining };
    (width, width == 1, encoding_failure(length.is_none(), first))
}

pub fn diagnostic_quote(single:bool,double:bool) -> (quote:u8)
    ensures quote == if single && !double { 34u8 } else { 39u8 },
{
    if single && !double { 34 } else { 39 }
}

pub fn escape_width(value:u32) -> (width:u8)
    ensures width == if value<=255 {2u8} else if value<=65535 {4u8} else {8u8},
{
    if value<=255 {2} else if value<=65535 {4} else {8}
}


#[derive(Debug, PartialEq, Eq)]
pub enum Baseline<T> { Explicit(T), MergeBase }

/// Local edits take precedence even when the caller supplied a baseline.
pub fn selection<T>(status: &str, configured: Option<T>) -> (result: Option<Baseline<T>>)
    ensures
        result.is_none() == (status@.len() != 0),
        status@.len() == 0 ==> match (configured, result) {
            (Some(input), Some(Baseline::Explicit(chosen))) => input == chosen,
            (None, Some(Baseline::MergeBase)) => true,
            _ => false,
        },
{
    if !status.is_empty() { return None; }
    match configured {
        Some(base) => Some(Baseline::Explicit(base)),
        None => Some(Baseline::MergeBase),
    }
}

/// The explicit query is terminal. Only a successful merge-base equal to
/// HEAD permits a second query, which must preserve the parent error too.
pub fn resolve_base<T, G, E, X, M, P>(selected: Baseline<T>, head: &str, git: G,
    explicit: X, merge: M, parent: P) -> (out: Result<String, E>)
    where X: FnOnce(G, T) -> Result<String,E>,
          M: FnOnce(G, &str) -> (G, Result<String,E>),
          P: FnOnce(G, &str) -> Result<String,E>,
    requires forall|base: T| explicit.requires((git,base)),
        merge.requires((git, head)), forall|g: G| parent.requires((g, head)),
    ensures match selected {
        Baseline::Explicit(base) => explicit.ensures((git,base),out),
        Baseline::MergeBase => exists|next:G, result:Result<String,E>|
            #[trigger] merge.ensures((git,head),(next,result))
            && match result {
                Err(e) => out == Err(e),
                Ok(ancestor) => if ancestor@ == head@ { parent.ensures((next,head),out) }
                    else { out == Ok(ancestor) },
            },
    },
{
    match selected {
        Baseline::Explicit(base) => explicit(git,base),
        Baseline::MergeBase => {
            let (next, result) = merge(git, head);
            match result {
                Err(error) => Err(error),
                Ok(ancestor) => if first_parent(head, ancestor.as_str()) {
                    parent(next, head)
                } else { Ok(ancestor) },
            }
        }
    }
}

/// A completed integration is checked against its first parent.
pub fn first_parent(head: &str, ancestor: &str) -> (needed: bool)
    ensures needed == (head@ == ancestor@),
{ head == ancestor }
}

#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::{OsStr, OsString},
    os::unix::{
        ffi::OsStrExt,
        process::{CommandExt, ExitStatusExt},
    },
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

/// The dispatcher executes only the observations required by the selected mode.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 895646bf6d416fbeda62483a712b7dd21511087bd7b0219250a30ce9f946b578 Translate revision_pair and resolve_base requests to Git OsStr arguments.
pub fn revisions(
    target_ref: &OsStr,
    configured: Option<&OsStr>,
    mut git: impl FnMut(&[&OsStr]) -> Result<String, String>,
) -> Result<Option<(String, String)>, String> {
    let status = git(&[
        "status".as_ref(),
        "--porcelain".as_ref(),
        "--untracked-files=normal".as_ref(),
    ]);
    revision_pair(
        status,
        configured,
        &mut git,
        |git| {
            let result = git(&[
                "rev-parse".as_ref(),
                "--verify".as_ref(),
                "HEAD^{commit}".as_ref(),
            ]);
            (git, result)
        },
        |git, selected, head| {
            resolve_base(
                selected,
                head,
                git,
                |git, base| {
                    let mut revision = OsString::from(base);
                    revision.push("^{commit}");
                    git(&[
                        "rev-parse".as_ref(),
                        "--verify".as_ref(),
                        "--end-of-options".as_ref(),
                        &revision,
                    ])
                },
                |git, head| {
                    let result = git(&["merge-base".as_ref(), target_ref, head.as_ref()]);
                    (git, result)
                },
                |git, head| {
                    git(&[
                        "rev-parse".as_ref(),
                        "--verify".as_ref(),
                        format!("{head}^1").as_ref(),
                    ])
                },
            )
        },
    )
}

/// Match the argument list emitted by the deployed development command on Git errors.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5862fb7d843f80a810347d73e45c05e80f4a93525a5456c9efec9425da1ca79a Iterate OS string UTF-8 chunks and Unicode categories and format escape_kind results.
pub(crate) fn quoted_arg(arg: &OsStr) -> String {
    use std::fmt::Write;
    let bytes = arg.as_bytes();
    let quote = char::from(diagnostic_quote(bytes.contains(&39), bytes.contains(&34)));
    let mut out = String::from(quote);
    for chunk in bytes.utf8_chunks() {
        for c in chunk.valid().chars() {
            let special = matches!(
                unicode_general_category::get_general_category(c).abbreviation(),
                "Cc" | "Cf" | "Cn" | "Co" | "Cs" | "Zs" | "Zl" | "Zp"
            );
            let value = u32::from(c);
            match escape_kind(value, quote.into(), special) {
                Escape::Slash => {
                    out.push(char::from(92));
                    out.push(c);
                }
                Escape::Newline => out.push_str(r"\n"),
                Escape::Return => out.push_str(r"\r"),
                Escape::Tab => out.push_str(r"\t"),
                Escape::Hex(2) => write!(&mut out, r"\x{value:02x}").unwrap(),
                Escape::Hex(4) => write!(&mut out, r"\u{value:04x}").unwrap(),
                Escape::Hex(_) => write!(&mut out, r"\U{value:08x}").unwrap(),
                Escape::Literal => out.push(c),
            }
        }
        for byte in chunk.invalid() {
            write!(&mut out, r"\udc{byte:02x}").unwrap();
        }
    }
    out.push(quote);
    out
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary be9cb93ae14947eb95e6f5881df30e6b48f545191f26689c3478da5a0cdacdfa Supply the native error code, rendered OS message and quoted file to launch_message.
fn launch_error(error: std::io::Error, file: Option<&OsStr>) -> String {
    launch_message(
        error.to_string(),
        error.raw_os_error(),
        file,
        |code, message| {
            let detail = message
                .strip_suffix(&format!(" (os error {code})"))
                .unwrap_or(message);
            format!("[Errno {code}] {detail}")
        },
        quoted_arg,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a14e3e0786a1aba40e3cb7e13228ff970dc24e89ecd0ee00392f60b2abaa4283 Supply native code and signal labels to termination and render the quoted argument list.
fn git_failure(args: &[&OsStr], status: std::process::ExitStatus) -> String {
    let list = std::iter::once(OsStr::new("git"))
        .chain(args.iter().copied())
        .map(quoted_arg)
        .collect::<Vec<_>>()
        .join(", ");
    let command = format!("Command '[{list}]'");
    let description = status.to_string();
    let label = description
        .split_once("(SIG")
        .and_then(|(_, tail)| tail.split(')').next());
    match termination(status.code(), status.signal(), label) {
        Termination::Code(code) => format!("{command} returned non-zero exit status {code}."),
        Termination::Signal(raw, name) => {
            format!("{command} died with <Signals.SIG{name}: {raw}>.")
        }
        Termination::Unknown(raw) => format!("{command} died with unknown signal {raw}."),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 27ed1808c45d5706c6a84356268de574063b212a42e961fe96b7dbb71b9e8cf8 Decode and normalize UTF-8 and format the decoder position from decoding_span.
fn git_text(bytes: &[u8]) -> Result<String, String> {
    let text = std::str::from_utf8(bytes).map_err(|error| {
        let start = error.valid_up_to();
        let value = bytes[start];
        let (width, single, why) = decoding_span(bytes.len() - start, error.error_len(), value);
        let culprit = if single {
            format!("byte 0x{value:02x} in position {start}")
        } else {
            format!("bytes in position {start}-{}", start + width - 1)
        };
        format!("'utf-8' codec can't decode {culprit}: {why}")
    })?;
    Ok(text
        .replace("\r\n", "\n")
        .replace('\r', "\n")
        .trim_end_matches('\n')
        .to_owned())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d7abe096657df15002b6751845e130864203691d0adda0dd2400813de05d0ace Capture Git output and status for git_result with native text and failure decoders.
fn git_observation(root: &Path, args: &[&OsStr]) -> Result<String, String> {
    let result = Command::new("git")
        .current_dir(root)
        .args(args)
        .stderr(Stdio::inherit())
        .output()
        .map_err(|error| launch_error(error, Some(OsStr::new("git"))))?;
    git_result(
        result.status.success(),
        || git_text(&result.stdout),
        || git_failure(args, result.status),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4318124e059e12b7016f961297704e48c467f2c35fb3d36a7f2b493680ee31a5 Supply native PATH components, file metadata and EXEC_OK probes to find_runner and runnable.
pub(crate) fn executable(program: &OsStr) -> Option<PathBuf> {
    let search = std::env::var_os("PATH").unwrap_or_else(|| OsString::from("/bin:/usr/bin"));
    let usable = |p: &Path| {
        runnable(p.is_file(), || {
            rustix::fs::access(p, rustix::fs::Access::EXEC_OK).is_ok()
        })
    };
    let path = Path::new(program);
    find_runner(
        search.is_empty(),
        program.as_bytes().contains(&b'/'),
        || usable(path).then(|| path.to_owned()),
        || {
            std::env::split_paths(&search)
                .map(|dir| dir.join(program))
                .find(|path| usable(path))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e0e8c3ba07ef32abcc087334f342b88c73a576e4c193e18268938276168360b5 Apply invoke_check arguments to a native Command and replace the process image.
pub fn run(
    entry: &OsStr,
    target_ref: &OsStr,
    runner: &OsStr,
    base: Option<&OsStr>,
) -> Result<(), String> {
    let root = std::env::current_dir().map_err(|error| error.to_string())?;
    let command = Command::new(root.join(entry));
    let choice = dispatch(
        revisions(target_ref, base, |args| git_observation(&root, args)),
        || {
            executable(runner).ok_or_else(|| {
                format!(
                    "{} is required on PATH for the fixed DELTA",
                    runner.to_string_lossy()
                )
            })
        },
    )?;
    let mut command = invoke_check(
        command,
        choice,
        |mut cmd, flag| {
            cmd.arg(flag);
            cmd
        },
        |mut cmd, flag, path, base, head| {
            cmd.arg(flag).arg(path).arg(base).arg(head);
            cmd
        },
    );
    Err(launch_error(command.exec(), None))
}
