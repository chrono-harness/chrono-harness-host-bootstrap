//! Offline runner entry for old scratch directories before a new allocator has run.
#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// The offline entry accepts the original first argument only when it is the sole argument.
pub fn retention_argument<T>(first: Option<T>, has_extra: bool) -> (argument: Option<T>)
    ensures argument == (if has_extra { Option::None } else { first }),
{
    if has_extra { None } else { first }
}
}

#[cfg(not(verus_keep_ghost))]
use std::ffi::OsStr;
#[cfg(not(verus_keep_ghost))]
use std::process::ExitCode;

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let mut arguments = std::env::args_os().skip(1);
    let Some(seconds) = retention_argument(arguments.next(), arguments.next().is_some()) else {
        eprintln!("usage: native-check.py [-h] seconds");
        eprintln!("native-check.py: error: the following arguments are required: seconds");
        return ExitCode::from(2);
    };
    let result = std::env::current_dir()
        .and_then(|directory| directory.canonicalize())
        .and_then(|root| {
            chrono_host_bootstrap::native_scratch::legacy_cli(&root, &seconds, OsStr::new("git"))
        });
    match result {
        Ok(code) => ExitCode::from(code),
        Err(error) => {
            eprintln!("native scratch: {error}");
            ExitCode::FAILURE
        }
    }
}
