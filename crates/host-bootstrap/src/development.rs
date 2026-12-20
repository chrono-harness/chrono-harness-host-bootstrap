//! Dispatch the host's development check from a fixed sequence of Git observations.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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
pub(crate) fn quoted_arg(arg: &OsStr) -> String {
    use std::fmt::Write;
    let bytes = arg.as_bytes();
    let quote = if bytes.contains(&39) && !bytes.contains(&34) {
        '"'
    } else {
        char::from(39)
    };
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
                    if value <= 255 {
                        write!(&mut out, r"\x{value:02x}").unwrap();
                    } else if value <= 65535 {
                        write!(&mut out, r"\u{value:04x}").unwrap();
                    } else {
                        write!(&mut out, r"\U{value:08x}").unwrap();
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
fn git_failure(args: &[&OsStr], status: std::process::ExitStatus) -> String {
    let list = std::iter::once(OsStr::new("git"))
        .chain(args.iter().copied())
        .map(quoted_arg)
        .collect::<Vec<_>>()
        .join(", ");
    let command = format!("Command '[{list}]'");
    if let Some(code) = status.code() {
        return format!("{command} returned non-zero exit status {code}.");
    }
    let raw = status.signal().unwrap_or(0);
    // Darwin and Linux both expose signal mnemonics through the native status Display.
    let description = status.to_string();
    if let Some((_, tail)) = description.split_once("(SIG") {
        if let Some(name) = tail.split(')').next() {
            return format!("{command} died with <Signals.SIG{name}: {raw}>.");
        }
    }
    format!("{command} died with unknown signal {raw}.")
}

#[cfg(not(verus_keep_ghost))]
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
        let why = if error.error_len().is_none() {
            "unexpected end of data"
        } else if !(0xc2..=0xf4).contains(&value) {
            "invalid start byte"
        } else {
            "invalid continuation byte"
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
fn git_observation(root: &Path, args: &[&OsStr]) -> Result<String, String> {
    let result = Command::new("git")
        .current_dir(root)
        .args(args)
        .stderr(Stdio::inherit())
        .output()
        .map_err(|error| launch_error(error, Some(OsStr::new("git"))))?;
    if !result.status.success() {
        return Err(git_failure(args, result.status));
    }
    git_text(&result.stdout)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn executable(program: &OsStr) -> Option<PathBuf> {
    let search = std::env::var_os("PATH").unwrap_or_else(|| OsString::from("/bin:/usr/bin"));
    if search.is_empty() {
        return None;
    }
    let usable =
        |p: &Path| p.is_file() && rustix::fs::access(p, rustix::fs::Access::EXEC_OK).is_ok();
    let path = Path::new(program);
    if std::os::unix::ffi::OsStrExt::as_bytes(program).contains(&b'/') {
        return usable(path).then(|| path.to_owned());
    }
    std::env::split_paths(&search)
        .map(|dir| dir.join(program))
        .find(|path| usable(path))
}

#[cfg(not(verus_keep_ghost))]
pub fn run(
    entry: &OsStr,
    target_ref: &OsStr,
    runner: &OsStr,
    base: Option<&OsStr>,
) -> Result<(), String> {
    let root = std::env::current_dir().map_err(|error| error.to_string())?;
    let mut command = Command::new(root.join(entry));
    match revisions(target_ref, base, |args| git_observation(&root, args))? {
        None => {
            command.arg("--native");
        }
        Some((base, head)) => {
            let path = executable(runner).ok_or_else(|| {
                format!(
                    "{} is required on PATH for the fixed DELTA",
                    runner.to_string_lossy()
                )
            })?;
            command.arg("--scoped").arg(path).arg(base).arg(head);
        }
    }
    Err(launch_error(command.exec(), None))
}
