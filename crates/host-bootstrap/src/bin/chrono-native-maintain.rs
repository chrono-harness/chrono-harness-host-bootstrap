//! Offline runner entry for old scratch directories before a new allocator has run.
#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn maintenance_exit<E,F:FnOnce(E)>(result:Result<u8,E>,report:F) -> (exit:u8)
    requires forall|error:E| report.requires((error,)),
    ensures match result { Ok(code)=>exit==code, Err(e)=>exit==1 && report.ensures((e,),()) },
{
    match result { Ok(code)=>code,Err(e)=>{report(e);1} }
}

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
// verus-boundary a7670d1f173b3c857ecbaf46218a0f068dde42334b155c8b34f47f628898bb13 Bind native argv, working directory and stderr to retention_argument, legacy_cli and maintenance_exit.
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
    ExitCode::from(maintenance_exit(result, |error| {
        eprintln!("native scratch: {error}")
    }))
}
