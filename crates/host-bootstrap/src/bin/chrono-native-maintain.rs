//! Offline runner entry for old scratch directories before a new allocator has run.
use std::ffi::OsStr;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args_os().skip(1);
    let (Some(seconds), None) = (arguments.next(), arguments.next()) else {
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
