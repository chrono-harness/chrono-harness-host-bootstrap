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
// verus-boundary c2152432459a047a47ddb56f1a6d8c2ce00419cdc3f4544d645b2c53c8683fbf Build OS commands for carrier_source and carrier_command and configure child-only descriptors via pre_exec.
pub fn command(
    root: &Path,
    program: &Path,
    args: &[&str],
    environment: &crate::bindings::Environment,
) -> Result<Command, String> {
    let inherited = std::env::var_os(ENV);
    let leases = crate::retention::active_descriptors()?;
    let carrier = carrier_source(inherited, leases.len());
    let prepare = |mut cmd: Command| {
        cmd.current_dir(root).args(args).env_clear();
        cmd.envs(
            environment
                .iter()
                .filter(|(key, _)| key.as_os_str() != OsStr::new(ENV)),
        );
        cmd
    };
    carrier_command(
        carrier,
        || prepare(Command::new(program)),
        || {
            let current_path = std::env::var_os("PATH").ok_or("PATH is missing")?;
            let search = current_path.to_str().ok_or("non UTF-8 PATH")?;
            let runtime = crate::files::resolve_program(root, "chrono-harness", Some(search))?;
            let mut cmd = Command::new(runtime);
            cmd.arg("exec-with-descriptors-v1").arg(program);
            Ok(prepare(cmd))
        },
        |mut cmd, value| {
            cmd.env(ENV, value);
            cmd
        },
        |mut cmd, inherited| {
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
            Ok(cmd)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
enum Carrier<T> { None, Inherited(T), Leases(Option<T>) }

fn carrier_command<T,C,E,D,W,I,L>(carrier:Carrier<T>, direct:D, wrapped:W, inherit:I, leases:L)
    -> (out:Result<C,E>)
    where D:FnOnce()->C, W:FnOnce()->Result<C,E>, I:FnOnce(C,T)->C, L:FnOnce(C,Option<T>)->Result<C,E>,
    requires direct.requires(()), wrapped.requires(()),
        forall|c:C,t:T| inherit.requires((c,t)), forall|c:C,t:Option<T>| leases.requires((c,t)),
    ensures match carrier {
        Carrier::None => out.is_ok() && direct.ensures((),out->Ok_0),
        Carrier::Inherited(value) => (out.is_err() && wrapped.ensures((),out))
            || (exists|cmd:C| #[trigger] wrapped.ensures((),Ok::<C,E>(cmd))
                && out.is_ok() && inherit.ensures((cmd,value),out->Ok_0)),
        Carrier::Leases(values) => (out.is_err() && wrapped.ensures((),out))
            || (exists|cmd:C| #[trigger] wrapped.ensures((),Ok::<C,E>(cmd))
                && leases.ensures((cmd,values),out)),
    },
{
    match carrier {
        Carrier::None => Ok(direct()),
        Carrier::Inherited(value) => Ok(inherit(wrapped()?,value)),
        Carrier::Leases(values) => leases(wrapped()?,values),
    }
}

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
