//! Process capabilities use the runner's existing Unix descriptor carrier at the exec boundary.
#[cfg(not(verus_keep_ghost))]
use std::{ffi::OsStr, path::Path, process::Command};
#[cfg(not(verus_keep_ghost))]
pub const ENV: &str = "CHRONO_PROCESS_FDS";

#[cfg(not(verus_keep_ghost))]
// verus-boundary d7e4b1d5bc7094332dde182535c97fe5e527e859f1e47328786d175316897349 Read inherited-descriptors-v1 from the OS process and decode the output_bytes selection.
pub fn available() -> Result<bool, String> {
    let out = Command::new("chrono-harness")
        .arg("inherited-descriptors-v1")
        .output()
        .map_err(|e| e.to_string())?;
    let stdout = crate::execution::output_bytes(out.status.success(), out.stdout, out.stderr)
        .map_err(|stderr| {
            String::from_utf8_lossy(&stderr)
                .trim_end_matches('\n')
                .to_owned()
        })?;
    serde_json::from_slice(&stdout).map_err(|e| e.to_string())
}

/// The helper replaces itself with the actual target, preserving the operation PID and native streams.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f2f30c12e134db5cd48779eb1aeef82513c4d88c4aafee190585f28c578e3c8a Configure the native process, environment and child-only pre_exec descriptors from carrier_source.
pub fn command(
    root: &Path,
    program: &Path,
    args: &[&str],
    environment: &crate::bindings::Environment,
) -> Result<Command, String> {
    let inherited = std::env::var_os(ENV);
    let leases = crate::retention::active_descriptors()?;
    let carrier = carrier_source(inherited, leases.len());
    let mut cmd = if !matches!(carrier, Carrier::None) {
        let current_path = std::env::var_os("PATH").ok_or("PATH is missing")?;
        let search = current_path.to_str().ok_or("non UTF-8 PATH")?;
        let runtime = crate::files::resolve_program(root, "chrono-harness", Some(search))?;
        let mut cmd = Command::new(runtime);
        cmd.arg("exec-with-descriptors-v1").arg(program);
        cmd
    } else {
        Command::new(program)
    };
    cmd.current_dir(root).args(args).env_clear();
    cmd.envs(
        environment
            .iter()
            .filter(|(key, _)| key.as_os_str() != OsStr::new(ENV)),
    );
    match carrier {
        Carrier::None => (),
        Carrier::Inherited(value) => {
            cmd.env(ENV, value);
        }
        Carrier::Leases(inherited) => {
            use std::{io, os::fd::AsRawFd, os::unix::process::CommandExt};
            let mut carrier = Vec::new();
            if let Some(inherited) = inherited {
                carrier.push(
                    inherited
                        .into_string()
                        .map_err(|_| "non UTF-8 ownership descriptors")?,
                );
            }
            carrier.extend(leases.iter().map(|fd| fd.as_raw_fd().to_string()));
            cmd.env(ENV, carrier.join(","));
            // The runner immediately duplicates and normalizes these child-only carriers.
            unsafe {
                cmd.pre_exec(move || {
                    for fd in &leases {
                        rustix::io::fcntl_setfd(fd, rustix::io::FdFlags::empty())
                            .map_err(io::Error::from)?;
                    }
                    Ok(())
                });
            }
        }
    }
    Ok(cmd)
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
enum Carrier<T> { None, Inherited(T), Leases(Option<T>) }

fn carrier_source<T>(inherited: Option<T>, leases: usize) -> (source: Carrier<T>)
    ensures (source is None) == (inherited.is_none() && leases == 0),
        source == match (leases, inherited) {
            (0, None) => Carrier::None,
            (0, Some(value)) => Carrier::Inherited(value),
            _ => Carrier::Leases(inherited),
        },
{
    if !needs_carrier(inherited.is_some(), leases) { return Carrier::None; }
    match inherited {
        Some(value) if leases == 0 => Carrier::Inherited(value),
        rest => Carrier::Leases(rest),
    }
}

pub fn needs_carrier(inherited: bool, leases: usize) -> (wrap: bool)
    ensures wrap == (inherited || leases > 0),
{ inherited || leases > 0 }
}
