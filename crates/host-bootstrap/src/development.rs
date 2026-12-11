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

/// A completed integration is checked against its first parent.
pub fn first_parent(head: &str, ancestor: &str) -> (needed: bool)
    ensures needed == (head@ == ancestor@),
{ head == ancestor }
}

#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::{OsStr, OsString},
    os::unix::process::CommandExt,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

/// The dispatcher executes only the observations required by the selected mode.
#[cfg(not(verus_keep_ghost))]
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
    let base = match selected {
        Baseline::Explicit(base) => {
            let mut revision = OsString::from(base);
            revision.push("^{commit}");
            git(&[
                "rev-parse".as_ref(),
                "--verify".as_ref(),
                "--end-of-options".as_ref(),
                &revision,
            ])?
        }
        Baseline::MergeBase => {
            let ancestor = git(&["merge-base".as_ref(), target_ref, head.as_ref()])?;
            if first_parent(&head, &ancestor) {
                git(&[
                    "rev-parse".as_ref(),
                    "--verify".as_ref(),
                    format!("{head}^1").as_ref(),
                ])?
            } else {
                ancestor
            }
        }
    };
    Ok(Some((base, head)))
}

#[cfg(not(verus_keep_ghost))]
fn git_observation(root: &Path, args: &[&OsStr]) -> Result<String, String> {
    let result = Command::new("git")
        .current_dir(root)
        .args(args)
        .stderr(Stdio::inherit())
        .output()
        .map_err(|error| error.to_string())?;
    if !result.status.success() {
        return Err(format!(
            "git {}: {}",
            args.iter()
                .map(|s| s.to_string_lossy())
                .collect::<Vec<_>>()
                .join(" "),
            result.status
        ));
    }
    let text = String::from_utf8(result.stdout).map_err(|error| error.to_string())?;
    Ok(text
        .replace("\r\n", "\n")
        .replace('\r', "\n")
        .trim_end_matches('\n')
        .to_owned())
}

#[cfg(not(verus_keep_ghost))]
fn executable(program: &OsStr) -> Option<PathBuf> {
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
    Err(command.exec().to_string())
}
