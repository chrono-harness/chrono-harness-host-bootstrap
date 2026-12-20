//! 在现有生命周期所有者的限时／限量内执行登记操作，保留并实时转交原字节。
#[cfg(verus_keep_ghost)]
use super::{self as policy, artifact_identity::equal_text};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity::equal_text;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn worker_result<T,P>(joined: Result<Result<T,String>,P>, failure:&str) -> (out:Result<T,String>)
    ensures match joined {
        Ok(r) => out == r,
        Err(_) => out.is_err() && out->Err_0@ == failure@,
    },
{
    match joined {
        Ok(result) => result,
        Err(_) => Err(failure.to_string()),
    }
}

pub fn operation_pipes<O,E>(output:Option<O>, errors:Option<E>) -> (result:Result<(O,E),&'static str>)
    ensures match (output,errors) {
        (None,_) => result.is_err() && result->Err_0@ == "missing operation stdout"@,
        (Some(_),None) => result.is_err() && result->Err_0@ == "missing operation stderr"@,
        (Some(a),Some(b)) => result == Ok((a,b)),
    },
{
    let Some(stdout) = output else { return Err("missing operation stdout"); };
    let Some(stderr) = errors else { return Err("missing operation stderr"); };
    Ok((stdout,stderr))
}

pub fn terminal<T>(wait:Result<(Option<i32>,Option<i32>),String>,
    stdout:Result<T,String>,stderr:Result<T,String>) -> (out:Result<(i32,T,T),String>)
    ensures match (wait,stdout,stderr) {
        (Err(e),_,_) => out == Err(e),
        (_,Err(e),_) => out == Err(e),
        (_,_,Err(e)) => out == Err(e),
        (Ok((code,signal)),Ok(a),Ok(b)) => match code {
            Some(c) => out == Ok((c,a,b)),
            None => if signal.is_some() && signal.unwrap()>0 {
                out.is_ok() && out->Ok_0.0 == -signal.unwrap() && out->Ok_0.1 == a && out->Ok_0.2 == b
            } else { out.is_err() && out->Err_0@ == "missing terminal operation status"@ }
        }
    },
{
    let ((code,signal),a,b)=joined_operation(wait,stdout,stderr)?;
    match policy::process_exit(code,signal) {
        Some(c)=>Ok((c,a,b)),
        None=>Err("missing terminal operation status".to_string()),
    }
}


/// Registration treats a writer panic as a transport failure. The runner
/// reports it as a write failure after waiting for the child.
pub fn query_result<O, E, W>(wait: Result<O,E>, writer: Result<W,E>)
    -> (result: Result<(O,W),E>)
    ensures result == match (wait, writer) {
        (_, Err(panic)) => Err(panic),
        (Err(error), _) => Err(error),
        (Ok(output), Ok(written)) => Ok((output, written)),
    },
{
    let written = writer?;
    Ok((wait?, written))
}

pub fn runner_result<O,E>(wait: Result<O,E>, writer: Result<Result<(),E>,E>)
    -> (result: Result<(O,Result<(),E>),E>)
    ensures result == match (wait, writer) {
        (Err(error), _) => Err(error),
        (Ok(output), Err(panic)) => Ok((output, Err(panic))),
        (Ok(output), Ok(written)) => Ok((output, written)),
    },
{
    let output = wait?;
    match writer {
        Err(error) => Ok((output, Err(error))),
        Ok(written) => Ok((output, written)),
    }
}

/// Select the channel before UTF-8 or JSON decoding. A failed status
/// always keeps the diagnostic bytes, including an empty stderr.
pub fn output_bytes(success: bool, stdout: Vec<u8>, stderr: Vec<u8>)
    -> (result: Result<Vec<u8>,Vec<u8>>)
    ensures result == if success { Ok(stdout) } else { Err(stderr) },
{
    if success { Ok(stdout) } else { Err(stderr) }
}

/// Replay and launch must agree about executable, argument order and side files.
pub fn bound_arguments(executable: String, declared: &[String], output: &str)
    -> (argv: Vec<String>)
    ensures
        argv@.len() == declared@.len() + 1,
        argv@[0]@ == executable@,
        forall|i: int| 0 <= i < declared@.len() ==> argv@[i+1]@ ==
            if declared@[i]@ == "{operation-output}"@ { output@ } else { declared@[i]@ },
{
    let mut argv = Vec::new();
    argv.push(executable);
    let mut i = 0;
    while i < declared.len()
        invariant
            0 <= i <= declared.len(),
            argv@.len() == i + 1,
            argv@[0]@ == executable@,
            forall|j: int| 0 <= j < i ==> argv@[j+1]@ ==
                if declared@[j]@ == "{operation-output}"@ { output@ } else { declared@[j]@ },
        decreases declared.len() - i,
    {
        let argument = operation_argument(declared[i].as_str(), output);
        argv.push(argument.to_string());
        i += 1;
    }
    argv
}

pub fn checked_arguments<'a, F:FnOnce(&'a str)->Result<(),String>>(
    executable:String, declared:&[String], output:Option<&'a str>, check:F,
) -> (result:Result<Vec<String>,String>)
    requires forall|s:&'a str| check.requires((s,)),
    ensures match output {
        None => result.is_err() && result->Err_0@ == "non UTF-8 bootstrap output path"@,
        Some(path) => match result {
            Err(e) => check.ensures((path,),Err::<(),String>(e)),
            Ok(argv) => {
                &&& check.ensures((path,),Ok::<(),String>(()))
                &&& argv@.len() == declared@.len() + 1
                &&& argv@[0]@ == executable@
                &&& forall|i:int| 0 <= i < declared.len() ==> argv@[i+1]@ ==
                    if declared@[i]@ == "{operation-output}"@ { path@ } else { declared@[i]@ }
            }
        }
    },
{
    let Some(path) = output else { return Err("non UTF-8 bootstrap output path".to_string()); };
    check(path)?;
    Ok(bound_arguments(executable,declared,path))
}

/// Never forward a failed write. A completed first write must preserve the
/// second writer's result, including a flush failure.
pub fn write_pair<E, F: FnOnce() -> Result<(), E>>(first: Result<(), E>, second: F)
    -> (result: Result<(), E>)
    requires first.is_ok() ==> second.requires(()),
    ensures match first { Err(e) => result == Err(e), Ok(()) => second.ensures((), result) },
{
    first?;
    second()
}

/// Both reader threads have already joined. Keep the original wait error first,
/// then stdout, then stderr, even when a later observation also failed.
pub fn joined_operation<W, T, E>(wait: Result<W, E>, stdout: Result<T, E>, stderr: Result<T, E>)
    -> (out: Result<(W, T, T), E>)
    ensures out == match (wait, stdout, stderr) {
        (Err(e), _, _) => Err(e),
        (_, Err(e), _) => Err(e),
        (_, _, Err(e)) => Err(e),
        (Ok(status), Ok(output), Ok(errors)) => Ok((status, output, errors)),
    },
{
    let status = wait?;
    let output = stdout?;
    let errors = stderr?;
    Ok((status, output, errors))
}

pub fn operation_argument<'a>(declared: &'a str, output: &'a str) -> (actual: &'a str)
    ensures actual@ == if declared@ == "{operation-output}"@ { output@ } else { declared@ },
{
    if equal_text(declared, "{operation-output}") { output } else { declared }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::files::{copy_hashed, file_identity};
#[cfg(not(verus_keep_ghost))]
pub(crate) use crate::registered_methods::methods;
#[cfg(not(verus_keep_ghost))]
pub use crate::registered_methods::{Method, read_methods};
#[cfg(not(verus_keep_ghost))]
use crate::{
    bindings::{self, Environment},
    verified_bindings as policy,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs::OpenOptions,
    io::{self, Read, Write},
    os::unix::process::ExitStatusExt,
    path::Path,
    process::Stdio,
    thread,
    time::Instant,
};

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Stream {
    pub path: String,
    pub sha256: String,
    pub size: u64,
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Operation {
    pub operation: String,
    pub tool: String,
    pub argv: Vec<String>,
    pub cwd: String,
    pub executable_sha256: String,
    pub pid: u32,
    pub exit_code: i32,
    pub stdout: Stream,
    pub stderr: Stream,
    pub duration_seconds: f64,
    #[cfg_attr(not(verus_keep_ghost), serde(skip_serializing_if = "Option::is_none"))]
    pub reused_from: Option<StreamOrigin>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct StreamOrigin {
    pub path: String,
    pub sha256: String,
}

pub fn stream_receipt<'a,F:FnOnce()->Result<Option<&'a str>,String>>(
    copied:Result<(String,u64),String>, relative:F,
) -> (out:Result<Stream,String>)
    requires relative.requires(()),
    ensures match copied {
        Err(e) => out == Err(e),
        Ok((digest,size)) => match out {
            Err(e) => relative.ensures((),Err::<Option<&str>,String>(e))
                || (relative.ensures((),Ok::<Option<&str>,String>(None)) && e@ == "non UTF-8 stream path"@),
            Ok(stream) => stream.size == size && stream.sha256 == digest
                && exists|path:&str| #[trigger] relative.ensures((),Ok::<Option<&str>,String>(Some(path)))
                    && path@ == stream.path@,
        },
    },
{
    let (sha256, size) = copied?;
    let Some(path) = relative()? else { return Err("non UTF-8 stream path".to_string()); };
    Ok(Stream {path:path.to_string(),sha256,size})
}
}

#[cfg(not(verus_keep_ghost))]
struct Tee<F: Write> {
    file: std::fs::File,
    forward: F,
}
#[cfg(not(verus_keep_ghost))]
impl<F: Write> Write for Tee<F> {
    // verus-boundary 45088e4a6222ee611d54deb03cb0213b6445d4e7453d2e8d4ddace6213e409ba Supply native file, forwarding and flush calls to write_pair.
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        write_pair(self.file.write_all(bytes), || {
            write_pair(self.forward.write_all(bytes), || self.forward.flush())
        })?;
        Ok(bytes.len())
    }
    // verus-boundary 32dbdad100694e80c5a2175505baf69136cf8d59939a7fa60f8e79dd699aaf0e Supply both native flush calls to write_pair.
    fn flush(&mut self) -> io::Result<()> {
        write_pair(self.file.flush(), || self.forward.flush())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dcbddb15bfc7143916d5a0789eb5617f7d23c1964b9134692962efd6350cb521 Open the native file and supply copy_hashed and OS path conversion to stream_receipt.
fn stream(
    root: &Path,
    path: &Path,
    input: impl Read,
    forward: impl Write,
) -> Result<Stream, String> {
    let file = OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|error| error.to_string())?;
    stream_receipt(copy_hashed(input, Tee { file, forward }), || {
        path.strip_prefix(root)
            .map(Path::to_str)
            .map_err(|error| error.to_string())
    })
}

/// Bind a declared side file to the same attempt and operation as its stdout.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 88be66d7cecd79bbb3015eefc615aa464d51a878a3eb31c6fc005fda5533244b Convert the side file OS path for checked_arguments and relative_path.
pub(crate) fn operation_argv(
    executable: String,
    method: &Method,
    stdout: &Path,
) -> Result<Vec<String>, String> {
    let output = stdout.with_extension("output");
    checked_arguments(
        executable,
        &method.argv,
        output.to_str(),
        crate::files::relative_path,
    )
}

/// 调用方供应当前宿主输出；测试使用标准 Write 接口观察同一条转交链。
/// 返回前等待原 Child 和两条流结束；这里不另造调度、限额或租约协议。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 18c0a0ea679c37cd3cfd851a79ff40b122cb22c33a3b3b00098163a7436a8988 Spawn the OS child, supply operation_pipes, join both worker threads and pass worker_result and Unix status to terminal.
pub fn run_operation(
    root: &Path,
    directory: &Path,
    index: usize,
    method: &Method,
    executable: &Path,
    environment: &Environment,
    stdout: impl Write + Send,
    stderr: impl Write + Send,
) -> Result<Operation, String> {
    let executable_sha256 = file_identity(executable)?.0;
    let program = executable
        .to_str()
        .ok_or("non UTF-8 operation executable")?
        .to_owned();
    let cwd = root.to_str().ok_or("non UTF-8 operation root")?.to_owned();
    let output_path = directory.join(format!("{index}.stdout"));
    let relative = output_path.strip_prefix(root).map_err(|e| e.to_string())?;
    let argv = operation_argv(program, method, relative)?;
    let arguments: Vec<_> = argv[1..].iter().map(String::as_str).collect();
    let mut command = bindings::command(root, executable, &arguments, environment)?;
    command.stdout(Stdio::piped()).stderr(Stdio::piped());
    let started = Instant::now();
    let mut child = command.spawn().map_err(|error| error.to_string())?;
    let pid = child.id();
    let (output, errors) = operation_pipes(child.stdout.take(), child.stderr.take())?;
    let error_path = directory.join(format!("{index}.stderr"));
    let (status, output, errors) = thread::scope(|scope| {
        let output = scope.spawn(|| stream(root, &output_path, output, stdout));
        let errors = scope.spawn(|| stream(root, &error_path, errors, stderr));
        let status = child.wait();
        // 两个 worker 都必须加入，再传播任一流或等待失败。
        (status, output.join(), errors.join())
    });
    let (exit_code, stdout, stderr) = terminal(
        status
            .map(|s| (s.code(), s.signal()))
            .map_err(|error| error.to_string()),
        worker_result(output, "operation stdout worker panicked"),
        worker_result(errors, "operation stderr worker panicked"),
    )?;
    Ok(Operation {
        operation: method.operation.clone(),
        tool: method.tool.clone(),
        argv,
        cwd,
        executable_sha256,
        pid,
        exit_code,
        stdout,
        stderr,
        duration_seconds: started.elapsed().as_secs_f64(),
        reused_from: None,
    })
}
