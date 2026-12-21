//! Offline runner entry for old scratch directories before a new allocator has run.
#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn offline<T,E,L,U,R>(first:Option<T>,extra:bool,legacy:L,usage:U,report:R) -> (exit:u8)
    where L:FnOnce(T)->Result<u8,E>,U:FnOnce(),R:FnOnce(E),
    requires forall|t:T| legacy.requires((t,)),usage.requires(()),forall|e:E| report.requires((e,)),
    ensures if extra || first.is_none() {exit==2 && usage.ensures((),())}
        else {legacy.ensures((first.unwrap(),),Ok::<u8,E>(exit))
            || (exit==1 && exists|e:E| #[trigger] legacy.ensures((first.unwrap(),),Err::<u8,E>(e))
                && report.ensures((e,),()))},
{
    let seconds=match retention_argument(first,extra) {
        Some(arg)=>arg,
        None=>{usage();return 2;},
    };
    maintenance_exit(legacy(seconds),report)
}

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
// verus-boundary 3466c7c3e49e41f448e95b14e77cc0044f798046771b3b2ab0943b8389cca78e Read OS arguments, canonicalize the working directory, invoke legacy_cli and write diagnostics under offline.
fn main() -> ExitCode {
    let mut arguments = std::env::args_os().skip(1);
    ExitCode::from(offline(
        arguments.next(),
        arguments.next().is_some(),
        |seconds| {
            std::env::current_dir()
                .and_then(|directory| directory.canonicalize())
                .and_then(|root| {
                    chrono_host_bootstrap::native_scratch::legacy_cli(
                        &root,
                        &seconds,
                        OsStr::new("git"),
                    )
                })
        },
        || {
            eprintln!("usage: native-check.py [-h] seconds");
            eprintln!("native-check.py: error: the following arguments are required: seconds");
        },
        |error| eprintln!("native scratch: {error}"),
    ))
}
