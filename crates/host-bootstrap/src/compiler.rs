//! Calls to the installed runner's public JSON commands.
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::query_bytes;
#[cfg(not(verus_keep_ghost))]
use serde::{Serialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs::File,
    io::{BufReader, Write},
    path::Path,
    process::{Command, Stdio},
    thread,
};

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 98345d6cf09e7c61391655ed166ecc9727cc85b29ad94bf0c1608d3e9d2f7552 Run the child and writer, decode UTF-8 and JSON after runner_result and query_bytes, and truncate at runner_diagnostic_length.
pub fn query<T: DeserializeOwned>(operation: &str, input: &impl Serialize) -> Result<T, String> {
    let mut data = serde_json::to_vec(input).map_err(|e| e.to_string())?;
    data.push(b'\n');
    let mut child = Command::new("chrono-harness")
        .arg(operation)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("chrono-harness {operation}: {e}"))?;
    let mut stdin = child.stdin.take().expect("piped runner stdin");
    let (output, written) = thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(&data));
        let output = child.wait_with_output();
        (output, writer.join())
    });
    let (output, written) = crate::execution::runner_result(
        output.map_err(|e| e.to_string()),
        written
            .map_err(|_| String::from("runner stdin writer panicked"))
            .map(|result| result.map_err(|error| error.to_string())),
    )?;
    let stdout = query_bytes(
        output.status.success(),
        output.stdout,
        output.stderr,
        written,
        || format!("chrono-harness {operation}: {}", output.status),
        |bytes| match String::from_utf8(bytes) {
            Ok(mut message) => {
                message.truncate(runner_diagnostic_length(message.as_bytes()));
                message
            }
            Err(error) => error.to_string(),
        },
        |error| error,
    )?;
    serde_json::from_slice(&stdout).map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0eb8e6773832c2ab7ee933753972962d0ef89b130530ced4c99d1e5d3abce3ee Transport the typed compiler-output-v1 request.
pub fn compiler<T: DeserializeOwned>(input: Value) -> Result<T, String> {
    query("compiler-output-v1", &input)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1c83b964422d25292bd4ed09463d1b4eb6859d9540b4c677672a6486b48937bd Read and decode the Cargo JSON stream for native_library_stem.
pub fn native_cargo_library(manifest: &str, original: &Path) -> Result<Vec<u8>, String> {
    let file = File::open(original).map_err(|error| format!("{}: {error}", original.display()))?;
    let rows = serde_json::Deserializer::from_reader(BufReader::new(file))
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map_err(|error| format!("{}: {error}", original.display()))?;
    crate::verified_cargo::native_library_stem(&rows, manifest)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OutputContract {
    pub version: String,
    pub commit: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9dab8dd64d3891c96d3a604afe2f5e6e95ff5ca6fdb3aa40f868e70fdbe0d180 Supply the compiler wire request and pass its replies to checked_proof_rows.
pub fn proof_rows(contract: &OutputContract, rows: &[&str]) -> Result<Vec<Option<bool>>, String> {
    let result: Vec<Option<bool>> =
        compiler(json!({"operation":"proof-rows","contract":contract,"rows":rows}))?;
    checked_proof_rows(rows.len(), result).map_err(str::to_owned)
}

verus! {
pub fn runner_diagnostic_length(bytes:&[u8]) -> (length:usize)
    ensures length <= bytes.len(),
        length > 0 ==> bytes[length - 1] != 10,
        forall|i:int| length <= i < bytes.len() ==> bytes[i] == 10,
{
    let mut end = bytes.len();
    while end > 0 && bytes[end-1] == 10
        invariant end <= bytes.len(),
            forall|i:int| end <= i < bytes.len() ==> bytes[i] == 10,
        decreases end,
    { end -= 1; }
    end
}

pub fn checked_proof_rows(expected: usize, replies: Vec<Option<bool>>)
    -> (result: Result<Vec<Option<bool>>, &'static str>)
    ensures match result {
        Ok(rows) => replies@.len() == expected && rows@ == replies@,
        Err(message) => replies@.len() != expected
            && message@ == "E_VERUS_BUILD: compiler response row count differs"@,
    },
{
    if replies.len() == expected {
        Ok(replies)
    } else {
        Err("E_VERUS_BUILD: compiler response row count differs")
    }
}
}
