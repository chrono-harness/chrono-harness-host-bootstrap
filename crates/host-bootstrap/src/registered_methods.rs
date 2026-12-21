//! Bootstrap consumes execution-methods before selecting the host build toolchain.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Executable resolution errors take precedence over an absent search path.
pub fn query_environment<P,S,F:FnOnce()->Option<S>>(program:Result<P,String>, path:F)
    -> (out:Result<(P,S),String>)
    requires path.requires(()),
    ensures match program {
        Err(e) => out == Err(e),
        Ok(file) => match out {
            Ok((p,s)) => file == p && path.ensures((),Some(s)),
            Err(e) => path.ensures((),None) && e@ == "PATH is missing"@,
        }
    },
{
    let executable = program?;
    let Some(search) = path() else { return Err("PATH is missing".to_string()); };
    Ok((executable,search))
}

/// The registration protocol drops exactly one trailing LF from decoded diagnostics.
pub fn diagnostic_length(bytes: &[u8]) -> (length: usize)
    ensures length == if bytes@.len() > 0 && bytes@[bytes@.len() - 1] == 10 {
        bytes@.len() - 1
    } else {
        bytes@.len() as int
    },
{
    let length = bytes.len();
    if length > 0 && bytes[length - 1] == 10 {
        length - 1
    } else {
        length
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::query_bytes;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    io::Write,
    process::{Command, Output, Stdio},
    thread,
};

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Method {
    pub owner: String,
    pub operation: String,
    pub tool: String,
    pub argv: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub output_contract: Option<crate::compiler::OutputContract>,
}

#[cfg(not(verus_keep_ghost))]
/// Read the registration response through the supplied command transport.
// verus-boundary f036a153185256bc7f3c10d0ebdd1f5a50ac809135bf9896d62ec8637160aec2 Adapt a supplied native Output transport to the registration query.
pub fn read_methods(
    registry: &[u8],
    invoke: impl FnOnce(&str, &str, &[u8]) -> Result<Output, String>,
) -> Result<BTreeMap<String, Vec<Method>>, String> {
    query_methods(registry, |program, argument, input| {
        invoke(program, argument, input).map(|output| (output, Ok(())))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 58924008264cb9b0843d14c3a288f288b082d90affde69646974e9d64f2c127c Decode OS output and truncate UTF-8 diagnostics at diagnostic_length for query_bytes.
fn query_methods(
    registry: &[u8],
    invoke: impl FnOnce(&str, &str, &[u8]) -> Result<(Output, std::io::Result<()>), String>,
) -> Result<BTreeMap<String, Vec<Method>>, String> {
    let (output, written) = invoke("chrono-judge-registration", "execution-methods", registry)?;
    let stdout = query_bytes(
        output.status.success(),
        output.stdout,
        output.stderr,
        written,
        || format!("registration query failed: {}", output.status),
        |bytes| match String::from_utf8(bytes) {
            Ok(mut reason) => {
                reason.truncate(diagnostic_length(reason.as_bytes()));
                reason
            }
            Err(error) => error.to_string(),
        },
        |error| error.to_string(),
    )?;
    crate::codec::decode(&stdout)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 60e6f9eb34e9231fca3f0772e83e1a3e5b217b9997f9d152e10875d09c13ee4e Supply PATH to query_environment, spawn the registration child and join the writer for query_result.
pub(crate) fn methods(registry: &[u8]) -> Result<BTreeMap<String, Vec<Method>>, String> {
    query_methods(registry, |program, argument, input| {
        let (executable, search) = query_environment(
            crate::files::resolve_program(std::path::Path::new("."), program, None),
            || std::env::var_os("PATH"),
        )?;
        let mut child = Command::new(executable)
            .env_clear()
            .env("PATH", search)
            .arg(argument)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|error| format!("{program}: {error}"))?;
        let mut stdin = child.stdin.take().expect("piped child stdin");
        thread::scope(|scope| {
            let writer = scope.spawn(move || stdin.write_all(input));
            let result = child.wait_with_output();
            crate::execution::query_result(
                result.map_err(|error| error.to_string()),
                writer
                    .join()
                    .map_err(|_| "registration input writer panicked".to_owned()),
            )
        })
    })
}
