//! Dispatch the host's development check from a fixed sequence of Git observations.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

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
// verus-boundary fe9d620388d474c9a387defcd97e4288151da9695cced02d1a68a59e0d2517a6 Translate selection and resolve_base queries into Git OsStr arguments.
pub fn revisions(
    target_ref: &OsStr,
    configured: Option<&OsStr>,
    mut git: impl FnMut(&[&OsStr]) -> Result<String, String>,
) -> Result<Option<(String, String)>, String> {
    let status = git(&[
        "status".as_ref(),
        "--porcelain".as_ref(),
        "--untracked-files=normal".as_ref(),
    ])?;
    let Some(selected) = selection(&status, configured) else {
        return Ok(None);
    };
    let head = git(&[
        "rev-parse".as_ref(),
        "--verify".as_ref(),
        "HEAD^{commit}".as_ref(),
    ])?;
    let base = resolve_base(
        selected,
        &head,
        &mut git,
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
    )?;
    Ok(Some((base, head)))
}

/// Match the argument list emitted by the deployed development command on Git errors.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 11e43a9bbfef1a4d285d7749200076446cf8bdbd774d2aae4c6f956e8459fc90 Iterate OS string UTF-8 chunks and Unicode categories and render diagnostic_quote and escape_width choices.
pub(crate) fn quoted_arg(arg: &OsStr) -> String {
    use std::fmt::Write;
    let bytes = arg.as_bytes();
    let quote = char::from(diagnostic_quote(bytes.contains(&39), bytes.contains(&34)));
    let mut out = String::from(quote);
    for chunk in bytes.utf8_chunks() {
        for c in chunk.valid().chars() {
            match c {
                c if c == quote || c == char::from(92) => {
                    out.push(char::from(92));
                    out.push(c);
                }
                '\n' => out.push_str(r"\n"),
                '\r' => out.push_str(r"\r"),
                '\t' => out.push_str(r"\t"),
                c if c != ' '
                    && matches!(
                        unicode_general_category::get_general_category(c).abbreviation(),
                        "Cc" | "Cf" | "Cn" | "Co" | "Cs" | "Zs" | "Zl" | "Zp"
                    ) =>
                {
                    let value = u32::from(c);
                    match escape_width(value) {
                        2 => write!(&mut out, r"\x{value:02x}").unwrap(),
                        4 => write!(&mut out, r"\u{value:04x}").unwrap(),
                        _ => write!(&mut out, r"\U{value:08x}").unwrap(),
                    }
                }
                c => out.push(c),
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
// verus-boundary c6f69eaaeb9d8d788a8c1b2c5f97677685f8f44239b6e7598bcbb20a2716e9e1 Format native io::Error numbers, OS messages and optional file names.
fn launch_error(error: std::io::Error, file: Option<&OsStr>) -> String {
    let Some(code) = error.raw_os_error() else {
        return error.to_string();
    };
    let message = error.to_string();
    let detail = message
        .strip_suffix(&format!(" (os error {code})"))
        .unwrap_or(&message);
    let mut text = format!("[Errno {code}] {detail}");
    if let Some(file) = file {
        text.push_str(": ");
        text.push_str(&quoted_arg(file));
    }
    text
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
// verus-boundary 1aa352fe7f649961673e3d192b9642648b6e2ffcf4114475b1ba06fa39584a35 Decode UTF-8 and normalize line endings, formatting encoding_failure with the decoder error span.
fn git_text(bytes: &[u8]) -> Result<String, String> {
    let text = std::str::from_utf8(bytes).map_err(|error| {
        let start = error.valid_up_to();
        let width = error.error_len().unwrap_or(bytes.len() - start);
        let value = bytes[start];
        let culprit = if width == 1 {
            format!("byte 0x{value:02x} in position {start}")
        } else {
            format!("bytes in position {start}-{}", start + width - 1)
        };
        let why = encoding_failure(error.error_len().is_none(), value);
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
// verus-boundary 086f345d410c442a5910623342d11e0526437cde0e0eac8d77f86f72b9a0e38e Supply PATH components, regular file and EXEC_OK probes to find_runner.
pub(crate) fn executable(program: &OsStr) -> Option<PathBuf> {
    let search = std::env::var_os("PATH").unwrap_or_else(|| OsString::from("/bin:/usr/bin"));
    let usable =
        |p: &Path| p.is_file() && rustix::fs::access(p, rustix::fs::Access::EXEC_OK).is_ok();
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
// verus-boundary e61343051dfb9d81313dfe4308c8617016f816050b50e97a4a10b62d92a21f19 Construct native argv from dispatch and replace the Unix process image.
pub fn run(
    entry: &OsStr,
    target_ref: &OsStr,
    runner: &OsStr,
    base: Option<&OsStr>,
) -> Result<(), String> {
    let root = std::env::current_dir().map_err(|error| error.to_string())?;
    let mut command = Command::new(root.join(entry));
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
    match choice {
        None => {
            command.arg("--native");
        }
        Some((path, base, head)) => {
            command.arg("--scoped").arg(path).arg(base).arg(head);
        }
    }
    Err(launch_error(command.exec(), None))
}
