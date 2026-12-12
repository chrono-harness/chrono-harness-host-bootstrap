//! Dispatch the component's original check command and select its native build steps.
use super::artifact_identity::equal_bytes;
use vstd::prelude::*;

verus! {
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode { Local, Scratch, Native, Usage }

pub fn mode(count: usize, first: &[u8]) -> (out: Mode)
    ensures
        (out is Local) == (count == 0),
        (out is Scratch) == (count == 1 && first@ == b"--native"@),
        (out is Native) == (count == 1 && first@ == b"--native-in-directory"@),
        (out is Usage) == (count > 1 || (count == 1
            && first@ != b"--native"@ && first@ != b"--native-in-directory"@)),
{
    assert(b"--native"@.len() == 8);
    assert(b"--native-in-directory"@.len() == 21);
    if count == 0 { Mode::Local }
    else if count != 1 { Mode::Usage }
    else if equal_bytes(first, b"--native") { Mode::Scratch }
    else if equal_bytes(first, b"--native-in-directory") { Mode::Native }
    else { Mode::Usage }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalStep { Install, Run }

pub fn local_steps() -> (steps: [LocalStep; 2])
    ensures steps[0] is Install, steps[1] is Run,
{ [LocalStep::Install, LocalStep::Run] }

pub fn failed_exec_code(legacy: bool, missing: bool, searched: bool) -> (status: u8)
    ensures status == (if missing && searched { 127u8 }
        else if legacy { 1u8 } else if missing { 127u8 } else { 126u8 }),
{
    if missing && searched { 127 } else if legacy { 1 } else if missing { 127 } else { 126 }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field { Name, Line, Percent, Literal }

// Only the string and integer positions from Bash's two gettext formats are substituted.
pub fn diagnostic_field(token: &[u8]) -> (field: Field)
    ensures
        (field is Name) == (token@ == seq![b'%', b's'] || token@ == seq![b'%', b'1', b'$', b's']),
        (field is Line) == (token@ == seq![b'%', b'd'] || token@ == seq![b'%', b'2', b'$', b'd']),
        (field is Percent) == (token@ == seq![b'%', b'%']),
        (field is Literal) == (!(field is Name) && !(field is Line) && !(field is Percent)),
{
    if equal_bytes(token, &[b'%', b's']) || equal_bytes(token, &[b'%', b'1', b'$', b's']) { Field::Name }
    else if equal_bytes(token, &[b'%', b'd']) || equal_bytes(token, &[b'%', b'2', b'$', b'd']) { Field::Line }
    else if equal_bytes(token, &[b'%', b'%']) { Field::Percent }
    else { Field::Literal }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step { MetadataProduct, MetadataTests, Offline, FormatProduct, FormatTests,
    Build, Test, SelectLibrary, CheckSources }

pub fn dependency_steps(each: bool) -> (steps: [Step; 9])
    ensures steps[0] is MetadataProduct,
        each ==> (steps[1] is FormatProduct && steps[2] is MetadataTests
            && steps[3] is FormatTests && steps[4] is Offline),
        !each ==> (steps[1] is MetadataTests && steps[2] is Offline
            && steps[3] is FormatProduct && steps[4] is FormatTests),
        steps[5] is Build, steps[6] is Test, steps[7] is SelectLibrary, steps[8] is CheckSources,
{
    use self::Step::*;
    if each {
        [MetadataProduct, FormatProduct, MetadataTests, FormatTests, Offline,
            Build, Test, SelectLibrary, CheckSources]
    } else {
        [MetadataProduct, MetadataTests, Offline, FormatProduct, FormatTests,
            Build, Test, SelectLibrary, CheckSources]
    }
}

pub fn local_manifest(path: &[u8], product: &[u8], tests: &[u8], each: bool, testing: bool)
    -> (accepted: bool)
    ensures accepted == (path@ == product@ || ((!each || testing) && path@ == tests@)),
{
    equal_bytes(path, product) || ((!each || testing) && equal_bytes(path, tests))
}

pub open spec fn matches_source(s: Seq<u8>, at: int, prefix: Seq<u8>, boundary: bool) -> bool {
    let end = at + prefix.len();
    &&& 0 <= at && end <= s.len()
    &&& forall|j:int| 0 <= j < prefix.len() ==> #[trigger] s[at+j] == prefix[j]
    &&& !boundary || end == s.len() || s[end] == b'.' || s[end] == b'/'
        || s[end] == b'?' || s[end] == b'#'
}

fn matches_at(s: &[u8], at: usize, prefix: &[u8], boundary: bool) -> (found: bool)
    requires at <= s.len(),
    ensures found == matches_source(s@, at as int, prefix@, boundary),
{
    if prefix.len() > s.len() - at { return false; }
    let mut i = 0;
    while i < prefix.len()
        invariant
            i <= prefix.len(), at + prefix.len() <= s.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] s@[at+j] == prefix@[j],
        decreases prefix.len()-i,
    {
        if s[at+i] != prefix[i] { return false; }
        i += 1;
    }
    let end = at+i;
    !boundary || end == s.len() || matches!(s[end], b'.' | b'/' | b'?' | b'#')
}

pub open spec fn excluded(s: Seq<u8>, at: int) -> bool {
    matches_source(s, at, b"github.com/chrono-harness/"@, false)
    || matches_source(s, at, b"github.com:chrono-harness/"@, false)
    || matches_source(s, at, b"github.com/chronoaiproject/chrono-harness"@, true)
    || matches_source(s, at, b"github.com:chronoaiproject/chrono-harness"@, true)
}

// JSON decoding and case folding belong to the caller. Scheme names are case sensitive.
pub fn remote_source(raw: &[u8], folded: &[u8]) -> (ok: bool)
    ensures ok == (matches_source(raw@, 0, b"registry+"@, false)
        || (matches_source(raw@, 0, b"git+"@, false)
            && forall|i:int| 0 <= i < folded.len() ==> !#[trigger] excluded(folded@, i))),
{
    if matches_at(raw, 0, b"registry+", false) { return true; }
    if !matches_at(raw, 0, b"git+", false) { return false; }
    let mut i = 0;
    while i < folded.len()
        invariant i <= folded.len(),
            !matches_source(raw@, 0, b"registry+"@, false),
            matches_source(raw@, 0, b"git+"@, false),
            forall|j:int| 0 <= j < i ==> !#[trigger] excluded(folded@, j),
        decreases folded.len()-i,
    {
        if matches_at(folded, i, b"github.com/chrono-harness/", false)
            || matches_at(folded, i, b"github.com:chrono-harness/", false)
            || matches_at(folded, i, b"github.com/chronoaiproject/chrono-harness", true)
            || matches_at(folded, i, b"github.com:chronoaiproject/chrono-harness", true)
        {
            assert(excluded(folded@, i as int));
            return false;
        }
        i += 1;
    }
    true
}

/// The native library must match before any proof is examined. execute()
/// proves the exact successful prefix and propagates the first failing exit.
pub fn check_proofs<T: super::hosted_setup::Operations<usize>>(
    native: u8, count: usize, ops: &mut T,
) -> (status: u8)
    ensures ({
        let start = old(ops).observations().len() as int;
        let trace = final(ops).observations();
        let n = trace.len() - start;
        &&& trace.take(start) == old(ops).observations()
        &&& if native != 0 {
            n == 0 && status == native
        } else {
            &&& 0 <= n <= count
            &&& if status == 0 { n == count } else { n > 0 && trace.last().1 == status }
            &&& forall|i:int| 0 <= i < n ==> (
                #[trigger] trace[start+i].0 == i
                && trace[start+i].1 == if i == n-1 { status } else { 0u8 })
        }
    }),
{
    if native != 0 {
        proof { assert(ops.observations().take(ops.observations().len() as int) =~= ops.observations()); }
        return native;
    }
    let mut indices: Vec<usize> = Vec::new();
    while indices.len() < count
        invariant indices.len() <= count,
            forall|i:int| 0 <= i < indices.len() ==> #[trigger] indices@[i] == i,
        decreases count-indices.len(),
    {
        indices.push(indices.len());
    }
    let ghost start = ops.observations().len() as int;
    let result = super::hosted_setup::execute(indices.as_slice(), ops);
    proof {
        let trace = ops.observations();
        let n = trace.len() - start;
        assert forall|i:int| 0 <= i < n implies (
            #[trigger] trace[start+i].0 == i
            && trace[start+i].1 == if i == n-1 { result } else { 0u8 }) by {
            assert(indices@[i] == i);
            if result != 0 && i == n-1 {
                assert(trace[start+i] == trace.last());
            } else {
                assert(trace[start+i] == (indices@[i], 0u8));
            }
        }
    }
    result
}

pub fn native_steps(build_first: bool) -> (steps: [Step; 6])
    ensures steps[0] is FormatProduct,
        build_first ==> (steps[1] is Build && steps[2] is FormatTests),
        !build_first ==> (steps[1] is FormatTests && steps[2] is Build),
        steps[3] is Test, steps[4] is SelectLibrary, steps[5] is CheckSources,
{
    use self::Step::*;
    if build_first {
        [FormatProduct, Build, FormatTests, Test, SelectLibrary, CheckSources]
    } else {
        [FormatProduct, FormatTests, Build, Test, SelectLibrary, CheckSources]
    }
}

pub fn accepts_mode(selected: Mode, temporary: bool, separate: bool, inner: bool) -> (ok: bool)
    ensures ok == if inner { separate && !temporary && selected is Native }
        else { !(selected is Usage) && !((temporary || separate) && selected is Native) },
{
    if inner {
        return separate && !temporary && matches!(selected, Mode::Native);
    }
    match selected {
        Mode::Usage => false,
        Mode::Native => !temporary && !separate,
        _ => true,
    }
}

#[derive(Clone, Copy, Debug)]
pub enum DirectoryStep { Create, Check, Remove }

#[derive(Clone, Copy)]
pub enum FixtureStep { Find, Directory, Link, Runner }

pub fn fixture_steps() -> (steps: [FixtureStep;4])
    ensures steps[0] is Find, steps[1] is Directory, steps[2] is Link, steps[3] is Runner,
{
    use self::FixtureStep::*;
    [Find, Directory, Link, Runner]
}

pub enum BinarySelection { Missing, Inaccessible, Ready }

pub fn proof_exit(code: u8, report_coverage: bool) -> (status: u8)
    ensures
        (status == 0) == (code == 0),
        !report_coverage ==> status == code,
        report_coverage && code != 0 ==> status == 1,
{
    if report_coverage && code != 0 { 1 } else { code }
}

pub fn binary_selection(selected: bool, executable: bool) -> (decision: BinarySelection)
    ensures
        (decision is Missing) == !selected,
        (decision is Inaccessible) == (selected && !executable),
        (decision is Ready) == (selected && executable),
{
    if !selected { BinarySelection::Missing }
    else if !executable { BinarySelection::Inaccessible }
    else { BinarySelection::Ready }
}

/// Bash ignores an interrupt delivered only to itself while waiting for a
/// foreground command. A terminating signal remains pending through cleanup.
pub fn pending_after_wait(parent: i32, child: Option<i32>) -> (signal: i32)
    ensures
        parent != 2 ==> signal == parent,
        parent == 2 && child == Some(2i32) ==> signal == 2,
        parent == 2 && child != Some(2i32) ==> signal == 0,
{
    if parent == 2 && !matches!(child, Some(2)) { 0 } else { parent }
}

pub fn stop_after_wait(status: u8, pending: i32) -> (code: u8)
    ensures
        pending == 0 ==> code == status,
        pending != 0 ==> code != 0,
        1 <= pending <= 127 ==> code as int == 128 + pending as int,
{
    if pending == 0 { status }
    else { super::native_policy::shell_exit(None, Some(pending)) }
}

pub fn trap_line(legacy: bool, end_line: usize) -> (line: usize)
    ensures line == (if legacy { end_line } else { 1usize }),
{
    if legacy { end_line } else { 1 }
}

pub fn in_temporary_directory<T: super::hosted_setup::Operations<DirectoryStep>>(ops: &mut T) -> (status: u8)
    ensures ({
        let start = old(ops).observations().len() as int;
        let trace = final(ops).observations();
        &&& trace.take(start) == old(ops).observations()
        &&& trace.len() > start
        &&& trace[start].0 is Create
        &&& if trace[start].1 != 0 {
            trace.len() == start + 1 && status == trace[start].1
        } else {
            &&& trace.len() == start + 3
            &&& trace[start + 1].0 is Check
            &&& trace[start + 2].0 is Remove
            &&& status == (if trace[start + 2].1 == 0 { trace[start + 1].1 }
                            else { trace[start + 2].1 })
        }
    }),
{
    let create = ops.apply(DirectoryStep::Create);
    if create != 0 { return create; }
    let check = ops.apply(DirectoryStep::Check);
    let cleanup = ops.apply(DirectoryStep::Remove);
    pipeline_exit(check, cleanup)
}

pub fn pipeline_exit(test: u8, tee: u8) -> (out: u8)
    ensures
        (out == 0) == (test == 0 && tee == 0),
        tee != 0 ==> out == tee,
        tee == 0 ==> out == test,
{
    if tee == 0 { test } else { tee }
}

pub fn consumer_exit(grep: u8) -> (out: u8)
    ensures (out == 0) == (grep == 0), grep != 0 ==> out == 1,
{
    if grep == 0 { 0 } else { 1 }
}
}

#[cfg(not(verus_keep_ghost))]
pub mod command {
    use super::{LocalStep, Mode, Step, failed_exec_code, local_steps, mode, native_steps};
    use crate::verified_bindings::{
        hosted_setup::{Operations, execute},
        native_policy::shell_exit,
    };
    use serde::Deserialize;
    use std::{
        env,
        ffi::{OsStr, OsString},
        fs::{self, File},
        io,
        os::unix::{
            ffi::{OsStrExt, OsStringExt},
            process::{CommandExt, ExitStatusExt},
        },
        path::{Path, PathBuf},
        process::{Command, ExitStatus, Stdio},
        sync::atomic::{AtomicI32, Ordering},
    };

    // This single-threaded CLI owns the dispositions only for the duration
    // of --native. Never run cleanup, allocate or print inside the handler.
    static PENDING: AtomicI32 = AtomicI32::new(0);

    extern "C" fn remember(signal: i32) {
        if signal == libc::SIGINT {
            let _ = PENDING.compare_exchange(0, signal, Ordering::Relaxed, Ordering::Relaxed);
        } else {
            PENDING.store(signal, Ordering::Relaxed);
        }
    }

    struct Signals(Vec<(i32, libc::sigaction)>);

    impl Signals {
        fn install() -> io::Result<Self> {
            let mut saved = Self(Vec::new());
            for signal in [libc::SIGHUP, libc::SIGINT, libc::SIGTERM] {
                // SAFETY: sigaction writes the previous disposition into old.
                // Use a new empty mask, leaving inherited ignores unchanged.
                unsafe {
                    let mut old = std::mem::zeroed::<libc::sigaction>();
                    if libc::sigaction(signal, std::ptr::null(), &mut old) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    if old.sa_sigaction == libc::SIG_IGN {
                        continue;
                    }
                    let mut handler = std::mem::zeroed::<libc::sigaction>();
                    handler.sa_sigaction = remember as *const () as libc::sighandler_t;
                    handler.sa_flags = libc::SA_RESTART;
                    libc::sigemptyset(&mut handler.sa_mask);
                    if libc::sigaction(signal, &handler, std::ptr::null_mut()) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    saved.0.push((signal, old));
                }
            }
            Ok(saved)
        }

        fn finish(self, code: u8) -> u8 {
            drop(self);
            let signal = PENDING.swap(0, Ordering::Relaxed);
            if signal != 0 {
                // SAFETY: the original disposition is restored. Only signal
                // this process, after the directory removal command has exited.
                unsafe { libc::raise(signal) };
            }
            super::stop_after_wait(code, signal)
        }
    }

    impl Drop for Signals {
        fn drop(&mut self) {
            for (signal, old) in self.0.drain(..) {
                // SAFETY: restore the action read for this same signal.
                unsafe { libc::sigaction(signal, &old, std::ptr::null_mut()) };
            }
        }
    }

    fn observe_child(signal: Option<i32>) {
        let parent = PENDING.load(Ordering::Relaxed);
        let next = super::pending_after_wait(parent, signal);
        if next != parent {
            let _ = PENDING.compare_exchange(parent, next, Ordering::Relaxed, Ordering::Relaxed);
        }
    }

    // Source positions belong to the host whose original Bash diagnostics callers see.
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Recipe {
        product: PathBuf,
        tests: PathBuf,
        sources: Vec<PathBuf>,
        lines: Lines,
        consumers: Option<Consumers>,
        temporary: Option<Temporary>,
        inner: Option<Inner>,
        dependencies: Option<Dependencies>,
        #[serde(default)]
        proofs: Vec<Proof>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Dependencies {
        metadata_line: usize,
        format_each: bool,
        source_failure: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Inner {
        path: PathBuf,
        missing: String,
        physical_test_binary: Option<(String, String)>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Proof {
        failure: Option<String>,
        artifact: PathBuf,
        sources: Vec<PathBuf>,
        line: usize,
        signal_line: usize,
        signal_command: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Temporary {
        git_runner: Option<GitRunner>,
        select_binary: Option<SelectBinary>,
        root: PathBuf,
        cleanup_line: usize,
        source_signal_line: Option<usize>,
        test_binary: Option<(String, String)>,
        logical_test_binary: Option<(String, String)>,
        #[serde(default)]
        prepend_debug: bool,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct GitRunner {
        mkdir: usize,
        link: usize,
        encode: usize,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct SelectBinary {
        source: PathBuf,
        variable: String,
        line: usize,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Consumers {
        required: Vec<String>,
        failure: String,
        grep_line: usize,
        color_after_manifest: bool,
        #[serde(default)]
        exports: std::collections::BTreeMap<String, String>,
        physical_test_binary: Option<(String, String)>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Lines {
        install: usize,
        runner: usize,
        scratch_owner: usize,
        scratch: usize,
        format_product: usize,
        format_tests: usize,
        build: usize,
        test: usize,
        select: usize,
        sources: usize,
    }

    struct Entry<'a> {
        name: &'a OsStr,
        line: &'a OsStr,
        builtin: &'a OsStr,
        missing: &'a OsStr,
        exec_missing: &'a OsStr,
    }

    // Render translated bytes once. Program names are opaque, including percent signs.
    fn translated(format: &OsStr, name: &OsStr, line: usize) -> Vec<u8> {
        use super::{Field, diagnostic_field};
        let mut bytes = format.as_bytes();
        let mut output = Vec::new();
        while let Some((&byte, rest)) = bytes.split_first() {
            let len = match bytes {
                [b'%', b'1' | b'2', b'$', _, ..] => 4,
                [b'%', _, ..] => 2,
                _ => 0,
            };
            if len > 0 {
                let token = &bytes[..len];
                match diagnostic_field(token) {
                    Field::Name => output.extend_from_slice(name.as_bytes()),
                    Field::Line => output.extend_from_slice(line.to_string().as_bytes()),
                    Field::Percent => output.push(b'%'),
                    Field::Literal => {
                        output.push(byte);
                        bytes = rest;
                        continue;
                    }
                }
                bytes = &bytes[len..];
            } else {
                output.push(byte);
                bytes = rest;
            }
        }
        output
    }

    struct Site<'a>(&'a Entry<'a>, usize);

    // Bash 3 prints the source command (including unexpanded variables)
    // and both members of an interrupted foreground pipeline.
    fn source_check(recipe: &Recipe) -> String {
        let mut text = r#"chrono-host-bootstrap check-compiler-sources native "$stem""#.to_owned();
        for path in &recipe.sources {
            text.push(' ');
            text.push_str(&path.to_string_lossy());
        }
        text
    }

    fn signal_name(status: ExitStatus) -> Option<(&'static str, i32)> {
        let signal = status.signal()?;
        let name = match signal {
            libc::SIGTERM => "Terminated",
            libc::SIGHUP => "Hangup",
            libc::SIGKILL => "Killed",
            _ => return None,
        };
        Some((name, signal))
    }

    fn pipeline_member(pid: u32, status: ExitStatus) -> String {
        let label = match signal_name(status) {
            Some((name, sig)) => format!("{name}: {sig}"),
            None if status.success() => "Done".to_string(),
            None => format!("Exit {}", status_code(status)),
        };
        format!("{pid:5} {label:23}")
    }

    impl Site<'_> {
        fn report(&self, code: u8, message: impl std::fmt::Display) -> u8 {
            let mut bytes = self.0.name.as_bytes().to_owned();
            bytes.push(b':');
            bytes.extend_from_slice(self.0.line.as_bytes());
            bytes.extend_from_slice(format!("{}: {message}", self.1).as_bytes());
            self.emit(code, bytes)
        }

        fn builtin(&self, code: u8, message: impl std::fmt::Display) -> u8 {
            let mut bytes = translated(self.0.builtin, self.0.name, self.1);
            bytes.extend_from_slice(message.to_string().as_bytes());
            self.emit(code, bytes)
        }

        fn emit(&self, code: u8, mut bytes: Vec<u8>) -> u8 {
            use io::Write;
            bytes.push(b'\n');
            let _ = io::stderr().lock().write_all(&bytes);
            code
        }

        fn launch_error(&self, program: &OsStr, err: io::Error) -> u8 {
            let name = program.to_string_lossy();
            match err.kind() {
                io::ErrorKind::NotFound if !program.as_bytes().contains(&b'/') => self.report(
                    127,
                    format_args!("{name}: {}", self.0.missing.to_string_lossy()),
                ),
                _ => {
                    let detail = err.to_string();
                    let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                    self.report(
                        if err.kind() == io::ErrorKind::NotFound {
                            127
                        } else {
                            126
                        },
                        format_args!("{name}: {reason}"),
                    )
                }
            }
        }

        fn run(&self, cmd: &mut Command) -> u8 {
            self.wait(cmd)
                .map_or_else(|code| code, |(_, status)| status_code(status))
        }

        fn wait(&self, cmd: &mut Command) -> Result<(u32, ExitStatus), u8> {
            let mut child = cmd
                .spawn()
                .map_err(|e| self.launch_error(cmd.get_program(), e))?;
            let status = child.wait().map_err(|e| self.report(1, e))?;
            Ok((child.id(), status))
        }

        fn foreground(
            &self,
            cmd: &mut Command,
            bash3: Option<bool>,
            source: impl FnOnce() -> (usize, String),
        ) -> u8 {
            let (pid, status) = match self.wait(cmd) {
                Ok(observed) => observed,
                Err(127) if bash3 == Some(true) && cmd.get_program().as_bytes().contains(&b'/') => {
                    return failed_exec_code(true, true, false);
                }
                Err(code) => return code,
            };
            if let Some(legacy) = bash3 {
                if cmd.get_program() != "rm" {
                    observe_child(status.signal());
                }
                if let Some((label, _)) = signal_name(status) {
                    if legacy {
                        let (line, command) = source();
                        Site(self.0, line).report(
                            1,
                            format_args!("{} {command}", pipeline_member(pid, status)),
                        );
                    } else {
                        eprintln!("{label}");
                    }
                }
            }
            status_code(status)
        }

        fn exec(&self, cmd: &mut Command, bash_major: &OsStr) -> u8 {
            let error = cmd.exec();
            let program = cmd.get_program();
            let searched = !program.as_bytes().contains(&b'/');
            let missing = error.kind() == io::ErrorKind::NotFound;
            let code = failed_exec_code(bash_major == "3", missing, searched);
            if searched && missing {
                let mut bytes = translated(self.0.builtin, self.0.name, self.1);
                bytes.extend_from_slice(b"exec: ");
                bytes.extend(translated(self.0.exec_missing, program, self.1));
                return self.emit(code, bytes);
            }
            let absolute = env::current_dir().unwrap_or_default().join(program);
            let detail = error.to_string();
            let reason = detail.split(" (os error ").next().unwrap_or(&detail);
            self.report(code, format_args!("{}: {reason}", absolute.display()))
        }
    }

    fn status_code(status: ExitStatus) -> u8 {
        shell_exit(status.code(), status.signal())
    }

    fn nonempty(name: &str) -> Option<OsString> {
        env::var_os(name).filter(|v| !v.is_empty())
    }

    fn coverage(message: &str) -> u8 {
        eprintln!("E_VERUS_COVERAGE: {message}");
        1
    }

    struct Local<'a> {
        entry: &'a Entry<'a>,
        bash_major: &'a OsStr,
        lines: &'a Lines,
    }

    impl Operations<LocalStep> for Local<'_> {
        fn apply(&mut self, step: LocalStep) -> u8 {
            match step {
                LocalStep::Install => Site(self.entry, self.lines.install)
                    .run(Command::new("/bin/sh").arg(".chrono-harness/ci/install.sh")),
                LocalStep::Run => {
                    let mut path = env::var_os("PWD").unwrap_or_default();
                    path.push("/.chrono-harness/bin:");
                    path.push(env::var_os("PATH").unwrap_or_default());
                    Site(self.entry, self.lines.runner).exec(
                        Command::new(".chrono-harness/bin/chrono-harness")
                            .arg("check")
                            .env("PATH", path)
                            .env(
                                "CHRONO_CHECK_SOURCE",
                                nonempty("CHRONO_CHECK_SOURCE").unwrap_or_else(|| "local".into()),
                            ),
                        self.bash_major,
                    )
                }
            }
        }
    }

    struct Native<'a> {
        test_git: &'a mut Option<PathBuf>,
        recipe: &'a Recipe,
        bash3: Option<bool>,
        entry: &'a Entry<'a>,
        scratch: PathBuf,
        target: OsString,
        library: OsString,
        proof_program: PathBuf,
        exports_active: bool,
        offline: bool,
    }

    impl Native<'_> {
        fn separate_targets(&self) -> bool {
            self.recipe
                .dependencies
                .as_ref()
                .is_some_and(|d| d.format_each)
        }

        fn child(&self, program: impl AsRef<OsStr>) -> Command {
            let mut command = Command::new(program);
            command.env("TMPDIR", &self.scratch);
            if !self.separate_targets() {
                command.env("CARGO_TARGET_DIR", &self.target);
            }
            if self.offline {
                command.env("CARGO_NET_OFFLINE", "true");
            }
            if let Some(path) = self.test_git.as_ref() {
                command.env("CHRONO_TEST_GIT", path);
            }
            if let Some(consumers) = self
                .recipe
                .consumers
                .as_ref()
                .filter(|_| self.exports_active)
            {
                for (name, binary) in &consumers.exports {
                    command.env(name, Path::new(&self.target).join("debug").join(binary));
                }
            }
            command
        }

        fn metadata(&self, testing: bool) -> u8 {
            let policy = self.recipe.dependencies.as_ref().unwrap();
            let manifest = if testing {
                &self.recipe.tests
            } else {
                &self.recipe.product
            };
            let path = self.scratch.join("dependencies.json");
            let site = Site(self.entry, policy.metadata_line);
            let output = match File::create(&path) {
                Ok(file) => file,
                Err(error) => {
                    let detail = error.to_string();
                    let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                    return site.report(1, format_args!("{}: {reason}", path.display()));
                }
            };
            let status = site.run(
                self.child("cargo")
                    .args(["metadata", "--locked", "--all-features", "--manifest-path"])
                    .arg(manifest)
                    .args(["--format-version", "1"])
                    .stdout(output),
            );
            if status != 0 {
                return status;
            }
            let cwd = match env::current_dir() {
                Ok(path) => path,
                Err(error) => return site.report(1, error),
            };
            let product = cwd.join(&self.recipe.product);
            let tests = cwd.join(&self.recipe.tests);
            let metadata: Option<serde_json::Value> = fs::read(path)
                .ok()
                .and_then(|data| serde_json::from_slice(&data).ok());
            let packages = metadata
                .as_ref()
                .and_then(|data| data["packages"].as_array());
            if packages.is_some_and(|items| {
                items.iter().all(|package| match &package["source"] {
                    serde_json::Value::Null => {
                        package["manifest_path"].as_str().is_some_and(|path| {
                            super::local_manifest(
                                path.as_bytes(),
                                product.as_os_str().as_bytes(),
                                tests.as_os_str().as_bytes(),
                                policy.format_each,
                                testing,
                            )
                        })
                    }
                    serde_json::Value::String(source) => {
                        super::remote_source(source.as_bytes(), source.to_lowercase().as_bytes())
                    }
                    _ => false,
                })
            }) {
                return 0;
            }
            if policy.format_each {
                eprintln!("unexpected dependency source in {}", manifest.display());
            } else {
                let project = manifest
                    .parent()
                    .and_then(Path::file_name)
                    .unwrap_or_default();
                eprintln!(
                    "unexpected source in {} dependencies",
                    project.to_string_lossy()
                );
            }
            1
        }

        fn format(&self, manifest: &Path, line: usize) -> u8 {
            Site(self.entry, line).foreground(
                self.child("cargo")
                    .args(["fmt", "--check", "--manifest-path"])
                    .arg(manifest),
                self.bash3,
                || {
                    (
                        line,
                        format!("cargo fmt --check --manifest-path {}", manifest.display()),
                    )
                },
            )
        }

        fn build(&self) -> u8 {
            let path = self.scratch.join("build.jsonl");
            let site = Site(self.entry, self.recipe.lines.build);
            let output = match File::create(&path) {
                Ok(file) => file,
                Err(error) => {
                    let detail = error.to_string();
                    let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                    return site.report(1, format_args!("{}: {reason}", path.display()));
                }
            };
            let mut cmd = self.child("cargo");
            cmd.args([
                "build",
                "--locked",
                "--message-format=json-render-diagnostics",
            ]);
            if self.separate_targets() {
                cmd.arg("--target-dir").arg(self.scratch.join("product"));
            }
            site.foreground(
                cmd.arg("--manifest-path")
                    .arg(&self.recipe.product)
                    .stdout(output),
                self.bash3,
                || (site.1, r#"cargo build --locked --message-format=json-render-diagnostics --manifest-path "$product" > "$scratch/build.jsonl""#.to_owned()),
            )
        }

        fn select_executable(&self, binary: &SelectBinary, test: &mut Command) -> u8 {
            let select = || -> io::Result<_> {
                let root = env::current_dir()?;
                self.child("chrono-harness")
                    .args(["compiler-output-v1", "select-cargo-bin"])
                    .arg(root.join(&self.recipe.product))
                    .arg(root.join(&binary.source))
                    .stdin(File::open(self.scratch.join("build.jsonl"))?)
                    .stderr(Stdio::inherit())
                    .output()
            };
            let mut path = match select() {
                Ok(output) if output.status.success() => Some(output.stdout),
                Ok(_) => None,
                Err(e) => {
                    Site(self.entry, binary.line).launch_error(OsStr::new("chrono-harness"), e);
                    None
                }
            };
            let selected = path.is_some();
            let mut bytes = path.take().unwrap_or_default();
            bytes.truncate(crate::template::command_path_end(&bytes));
            bytes.retain(|b| *b != 0);
            let file = OsString::from_vec(bytes);
            let accessible =
                rustix::fs::access(Path::new(&file), rustix::fs::Access::EXEC_OK).is_ok();
            match super::binary_selection(selected, accessible) {
                super::BinarySelection::Missing => {
                    coverage("native release entry was not identified")
                }
                super::BinarySelection::Inaccessible => {
                    coverage("native release executable is missing")
                }
                super::BinarySelection::Ready => {
                    test.env(&binary.variable, file);
                    0
                }
            }
        }

        fn test(&mut self) -> u8 {
            let recipe = self.recipe;
            let site = Site(self.entry, recipe.lines.test);
            let Some(consumers) = &recipe.consumers else {
                let mut test = self.child("cargo");
                test.args(["test", "--locked", "--manifest-path"])
                    .arg(&recipe.tests);
                if let Some((name, binary)) = recipe
                    .inner
                    .as_ref()
                    .and_then(|i| i.physical_test_binary.as_ref())
                {
                    let target = fs::canonicalize(&self.target).unwrap_or_else(|error| {
                        let detail = error.to_string();
                        let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                        site.builtin(
                            1,
                            format_args!("cd: {}: {reason}", self.target.to_string_lossy()),
                        );
                        PathBuf::from("/")
                    });
                    test.env(name, target.join("debug").join(binary));
                }
                if let Some(temporary) = &recipe.temporary {
                    if let Some(binary) = &temporary.select_binary {
                        let status = self.select_executable(binary, &mut test);
                        if status != 0 {
                            return status;
                        }
                    }
                    if let Some(lines) = &temporary.git_runner {
                        let mut fixture = Fixture {
                            native: self,
                            lines,
                            test: &mut test,
                        };
                        let status = execute(&super::fixture_steps(), &mut fixture);
                        if status != 0 {
                            return status;
                        }
                    }
                    let debug = Path::new(&self.target).join("debug");
                    if let Some((name, program)) = &temporary.test_binary {
                        let physical = fs::canonicalize(&debug).unwrap_or_else(|error| {
                            let detail = error.to_string();
                            let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                            site.builtin(1, format_args!("cd: {}: {reason}", debug.display()));
                            PathBuf::from("/")
                        });
                        test.env(name, physical.join(program));
                    }
                    if let Some((name, program)) = &temporary.logical_test_binary {
                        test.env(name, debug.join(program));
                    }
                    if temporary.prepend_debug {
                        let mut path = debug.into_os_string();
                        path.push(":");
                        path.push(env::var_os("PATH").unwrap_or_default());
                        test.env("PATH", path);
                    }
                }
                return site.foreground(&mut test, self.bash3, || {
                    let mut text = String::new();
                    if let Some(t) = &recipe.temporary {
                        if let Some(binary) = &t.select_binary {
                            text.push_str(&format!(r#"{}="$executable" "#, binary.variable));
                        }
                        if let Some((key, binary)) = &t.test_binary {
                            text.push_str(&format!(
                                r#"{key}="$(cd "$CARGO_TARGET_DIR/debug" && pwd -P)/{binary}" "#
                            ));
                        }
                        if let Some((key, binary)) = &t.logical_test_binary {
                            text.push_str(&format!(r#"{key}="$CARGO_TARGET_DIR/debug/{binary}" "#));
                        }
                        if t.prepend_debug {
                            text.push_str(r#"PATH="$CARGO_TARGET_DIR/debug:$PATH" "#);
                        }
                    }
                    text.push_str(&format!(
                        "cargo test --locked --manifest-path {}",
                        recipe.tests.display()
                    ));
                    if recipe
                        .temporary
                        .as_ref()
                        .is_some_and(|t| t.git_runner.is_some())
                    {
                        text.push_str(r#" --config "target.'cfg(all())'.runner=$test_runner""#);
                    }
                    (site.1, text)
                });
            };
            self.exports_active = !consumers.exports.is_empty();
            let mut test = self.child("cargo");
            test.arg("test");
            if !consumers.color_after_manifest {
                test.args(["--color", "never"]);
            }
            test.arg("--locked");
            if self.separate_targets() {
                test.arg("--target-dir").arg(self.scratch.join("tests"));
            }
            test.arg("--manifest-path").arg(&recipe.tests);
            if consumers.color_after_manifest {
                test.args(["--color", "never"]);
            }
            test.args(["--", "--format", "pretty"]);
            if let Some((name, binary)) = &consumers.physical_test_binary {
                let target = fs::canonicalize(&self.target).unwrap_or_else(|error| {
                    let detail = error.to_string();
                    let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                    site.builtin(
                        1,
                        format_args!("cd: {}: {reason}", self.target.to_string_lossy()),
                    );
                    PathBuf::from("/")
                });
                test.env(name, target.join("debug").join(binary));
            }

            let log = self.scratch.join("tests.log");
            let (reader, writer) = match io::pipe() {
                Ok(pipe) => pipe,
                Err(error) => return site.report(1, error),
            };
            let cargo = test.stdout(writer).spawn();
            drop(test);
            let tee = site.wait(self.child("tee").arg(&log).stdin(reader));
            let cargo = match cargo {
                Ok(mut child) => child
                    .wait()
                    .map(|status| (child.id(), status))
                    .map_err(|e| site.report(1, e)),
                Err(error) => Err(site.launch_error(OsStr::new("cargo"), error)),
            };
            if let (Some(legacy), Ok((left, test)), Ok((right, log))) = (self.bash3, cargo, tee) {
                observe_child(test.signal().or(log.signal()));
                if signal_name(test).is_some() || signal_name(log).is_some() {
                    if legacy {
                        site.report(1, format_args!("{} cargo test --color never --locked --manifest-path {} -- --format pretty\n     {} | tee \"$scratch/tests.log\"",
                            pipeline_member(left, test), recipe.tests.display(), pipeline_member(right, log)));
                    } else if let Some((label, _)) = signal_name(log).or_else(|| signal_name(test))
                    {
                        eprintln!("{label}");
                    }
                }
            }
            let test_status = cargo.map_or_else(|code| code, |(_, status)| status_code(status));
            let tee_status = tee.map_or_else(|code| code, |(_, status)| status_code(status));
            let result = super::pipeline_exit(test_status, tee_status);
            if result != 0 {
                return result;
            }
            if self.separate_targets() {
                return Site(self.entry, consumers.grep_line).run(
                    self.child("cargo")
                        .args(["run", "--quiet", "--locked", "--manifest-path"])
                        .arg(&recipe.product)
                        .arg("--target-dir")
                        .arg(self.scratch.join("product"))
                        .args(["--example", "required_consumers", "--"])
                        .arg(log)
                        .args(&consumers.required),
                );
            }
            for name in &consumers.required {
                let found = Site(self.entry, consumers.grep_line).foreground(
                    self.child("grep")
                        .arg("-Fxq")
                        .arg(format!("test {name} ... ok"))
                        .arg(&log),
                    self.bash3,
                    || {
                        (
                            consumers.grep_line.saturating_sub(1),
                            r#"grep -Fxq "test $consumer ... ok" "$scratch/tests.log""#.to_owned(),
                        )
                    },
                );
                if super::consumer_exit(found) != 0 {
                    return coverage(&format!("{}: {name}", consumers.failure));
                }
            }
            0
        }

        fn select(&mut self) -> u8 {
            let mut cmd = self.child("chrono-host-bootstrap");
            let cwd = match env::current_dir() {
                Ok(dir) => dir,
                Err(error) => {
                    eprintln!("{error}");
                    return coverage("native library was not identified");
                }
            };
            cmd.arg("select-native-cargo-library")
                .arg(cwd.join(&self.recipe.product))
                .arg(self.scratch.join("build.jsonl"))
                .stdin(Stdio::inherit())
                .stderr(Stdio::inherit());
            let output = cmd.output();
            if let Ok(result) = &output {
                observe_child(result.status.signal());
            }
            match output {
                Ok(result) if result.status.success() => {
                    let mut value = result.stdout;
                    value.truncate(crate::template::command_path_end(&value));
                    value.retain(|b| *b != 0);
                    self.library = OsString::from_vec(value);
                    0
                }
                result => {
                    if let Err(error) = result {
                        Site(self.entry, self.recipe.lines.select)
                            .launch_error(cmd.get_program(), error);
                    }
                    coverage("native library was not identified")
                }
            }
        }
    }

    struct Fixture<'a, 'b> {
        native: &'a mut Native<'b>,
        lines: &'a GitRunner,
        test: &'a mut Command,
    }

    impl Operations<super::FixtureStep> for Fixture<'_, '_> {
        fn apply(&mut self, step: super::FixtureStep) -> u8 {
            use super::FixtureStep::*;
            let native = &mut self.native;
            let bin = native.scratch.join("test-bin");
            let status = match step {
                Find => {
                    let Some(path) =
                        super::super::development::executable(OsStr::new("chrono-test-git"))
                    else {
                        eprintln!("chrono-test-git is required by filemap tests");
                        return 1;
                    };
                    self.test.env("CHRONO_TEST_GIT", &path);
                    *native.test_git = Some(path);
                    0
                }
                Directory => Site(native.entry, self.lines.mkdir).foreground(
                    native.child("mkdir").arg(&bin),
                    native.bash3,
                    || (self.lines.mkdir, r#"mkdir "$scratch/test-bin""#.into()),
                ),
                Link => Site(native.entry, self.lines.link).foreground(
                    native
                        .child("ln")
                        .arg("-s")
                        .arg(native.test_git.as_ref().unwrap())
                        .arg(bin.join("git")),
                    native.bash3,
                    || {
                        (
                            self.lines.link,
                            r#"ln -s "$CHRONO_TEST_GIT" "$scratch/test-bin/git""#.into(),
                        )
                    },
                ),
                Runner => {
                    let mut path = OsString::from("PATH=");
                    path.push(bin);
                    path.push(":");
                    path.push(env::var_os("PATH").unwrap_or_default());
                    let output = native
                        .child("jq")
                        .args(["-cn", "--arg", "path"])
                        .arg(path)
                        .arg(r#"["/usr/bin/env", $path]"#)
                        .stdin(Stdio::inherit())
                        .stderr(Stdio::inherit())
                        .output();
                    let mut bytes = match output {
                        Ok(out) if out.status.success() => out.stdout,
                        Ok(out) => return status_code(out.status),
                        Err(error) => {
                            return Site(native.entry, self.lines.encode)
                                .launch_error(OsStr::new("jq"), error);
                        }
                    };
                    bytes.truncate(crate::template::command_path_end(&bytes));
                    let mut value = OsString::from("target.'cfg(all())'.runner=");
                    value.push(OsString::from_vec(bytes));
                    self.test.arg("--config").arg(value);
                    0
                }
            };
            super::stop_after_wait(status, PENDING.load(Ordering::Relaxed))
        }
    }

    impl Operations<usize> for Native<'_> {
        fn apply(&mut self, index: usize) -> u8 {
            let proof = &self.recipe.proofs[index];
            let status = Site(self.entry, proof.line).foreground(
                self.child(&self.proof_program)
                    .args(["check-compiler-sources", "proof"])
                    .arg(&proof.artifact)
                    .args(&proof.sources),
                self.bash3,
                || (proof.signal_line, proof.signal_command.clone()),
            );
            if status != 0 {
                if let Some(message) = &proof.failure {
                    coverage(message);
                }
            }
            let status = super::proof_exit(status, proof.failure.is_some());
            super::stop_after_wait(status, PENDING.load(Ordering::Relaxed))
        }
    }

    impl Operations<Step> for Native<'_> {
        fn apply(&mut self, step: Step) -> u8 {
            let r = self.recipe;
            let pending = PENDING.load(Ordering::Relaxed);
            if pending != 0 {
                return super::stop_after_wait(0, pending);
            }
            let status = match step {
                Step::MetadataProduct => self.metadata(false),
                Step::MetadataTests => self.metadata(true),
                Step::Offline => {
                    self.offline = true;
                    0
                }
                Step::FormatProduct => self.format(&r.product, r.lines.format_product),
                Step::FormatTests => self.format(&r.tests, r.lines.format_tests),
                Step::Build => self.build(),
                Step::Test => self.test(),
                Step::SelectLibrary => self.select(),
                Step::CheckSources => {
                    // Bash remembers the lookup from the first foreground call,
                    // including the symlink name if the tool later disappears.
                    if !r.proofs.is_empty() {
                        if let Some(path) = super::super::development::executable(OsStr::new(
                            "chrono-host-bootstrap",
                        )) {
                            self.proof_program = path;
                        }
                    }
                    let status = Site(self.entry, r.lines.sources).foreground(
                        self.child(&self.proof_program)
                            .args(["check-compiler-sources", "native"])
                            .arg(&self.library)
                            .args(&r.sources),
                        self.bash3,
                        || {
                            (
                                r.temporary.as_ref().map_or(r.lines.sources, |t| {
                                    t.source_signal_line
                                        .unwrap_or_else(|| t.cleanup_line.saturating_sub(1))
                                }),
                                source_check(r),
                            )
                        },
                    );
                    if status == 0 {
                        0
                    } else {
                        coverage(
                            r.dependencies
                                .as_ref()
                                .map_or("native library differs from required sources", |d| {
                                    d.source_failure.as_str()
                                }),
                        )
                    }
                }
            };
            super::stop_after_wait(status, PENDING.load(Ordering::Relaxed))
        }
    }

    fn run_native(
        recipe: &Recipe,
        entry: &Entry<'_>,
        scratch: PathBuf,
        bash3: Option<bool>,
        test_git: &mut Option<PathBuf>,
    ) -> u8 {
        let target =
            nonempty("CARGO_TARGET_DIR").unwrap_or_else(|| scratch.join("cargo").into_os_string());
        let mut native = Native {
            test_git,
            recipe,
            bash3,
            entry,
            scratch,
            target,
            library: OsString::new(),
            proof_program: PathBuf::from("chrono-host-bootstrap"),
            exports_active: false,
            offline: false,
        };
        let result = if let Some(d) = &recipe.dependencies {
            execute(&super::dependency_steps(d.format_each), &mut native)
        } else {
            execute(
                &native_steps(
                    recipe.consumers.is_some()
                        || recipe.temporary.is_some()
                        || recipe.inner.is_some(),
                ),
                &mut native,
            )
        };
        super::check_proofs(result, recipe.proofs.len(), &mut native)
    }

    struct Directory<'a> {
        test_git: Option<PathBuf>,
        recipe: &'a Recipe,
        entry: &'a Entry<'a>,
        temporary: &'a Temporary,
        bash3: bool,
        scratch: PathBuf,
    }

    impl Operations<super::DirectoryStep> for Directory<'_> {
        fn apply(&mut self, step: super::DirectoryStep) -> u8 {
            use super::DirectoryStep::*;
            match step {
                Create => self.create(),
                Check => run_native(
                    self.recipe,
                    self.entry,
                    self.scratch.clone(),
                    Some(self.bash3),
                    &mut self.test_git,
                ),
                Remove => {
                    let target = nonempty("CARGO_TARGET_DIR")
                        .unwrap_or_else(|| self.scratch.join("cargo").into_os_string());
                    Site(
                        self.entry,
                        super::trap_line(self.bash3, self.temporary.cleanup_line),
                    )
                    .foreground(
                        Command::new("rm")
                            .envs(self.test_git.iter().map(|p| ("CHRONO_TEST_GIT", p)))
                            .args(["-rf", "--"])
                            .arg(&self.scratch)
                            .env("TMPDIR", &self.scratch)
                            .env("CARGO_TARGET_DIR", target),
                        Some(self.bash3),
                        || {
                            let last = self.recipe.proofs.last().map_or_else(
                                || source_check(self.recipe),
                                |proof| proof.signal_command.clone(),
                            );
                            (self.temporary.cleanup_line, last)
                        },
                    )
                }
            }
        }
    }

    impl Directory<'_> {
        fn create(&mut self) -> u8 {
            let Self {
                recipe,
                entry,
                temporary,
                ..
            } = *self;
            let root = match env::current_dir() {
                Ok(cwd) => cwd.join(&temporary.root),
                Err(error) => return Site(entry, recipe.lines.scratch_owner).report(1, error),
            };
            let status = Site(entry, recipe.lines.scratch_owner)
                .run(Command::new("mkdir").arg("-p").arg(&root));
            if status != 0 {
                return status;
            }
            let output = Command::new("mktemp")
                .arg("-d")
                .arg(root.join("check.XXXXXXXX"))
                .stdin(Stdio::inherit())
                .stderr(Stdio::inherit())
                .output();
            let mut bytes = match output {
                Ok(result) if result.status.success() => result.stdout,
                Ok(result) => return status_code(result.status),
                Err(error) => {
                    return Site(entry, recipe.lines.scratch)
                        .launch_error(OsStr::new("mktemp"), error);
                }
            };
            bytes.truncate(crate::template::command_path_end(&bytes));
            self.scratch = PathBuf::from(OsString::from_vec(bytes));
            0
        }
    }

    pub fn run(
        inner: bool,
        name: &OsStr,
        bash_major: &OsStr,
        recipe_path: &Path,
        args: &[OsString],
    ) -> u8 {
        let (entry, recipe_path, args) = match args {
            [line, builtin, missing, exec_missing, recipe, rest @ ..]
                if recipe_path.as_os_str() == "--bash-messages" =>
            {
                (
                    Entry {
                        name,
                        line,
                        builtin,
                        missing,
                        exec_missing,
                    },
                    Path::new(recipe),
                    rest,
                )
            }
            _ => (
                Entry {
                    name,
                    line: OsStr::new(" line "),
                    builtin: OsStr::new("%s: line %d: "),
                    missing: OsStr::new("command not found"),
                    exec_missing: OsStr::new("%s: not found"),
                },
                recipe_path,
                args,
            ),
        };
        let entry = &entry;
        let selected = if inner {
            Mode::Native
        } else {
            mode(
                args.len(),
                args.first().map_or(&[], |value| value.as_bytes()),
            )
        };
        if selected == Mode::Usage {
            eprintln!("usage: ./check.sh [--native]");
            return 2;
        }
        let recipe: Recipe = match fs::read(recipe_path)
            .map_err(|e| e.to_string())
            .and_then(|bytes| serde_json::from_slice(&bytes).map_err(|e| e.to_string()))
        {
            Ok(recipe) => recipe,
            Err(error) => {
                eprintln!("{}: {error}", recipe_path.display());
                return 1;
            }
        };
        if !super::accepts_mode(
            selected,
            recipe.temporary.is_some(),
            recipe.inner.is_some(),
            inner,
        ) {
            eprintln!("usage: ./check.sh [--native]");
            return 2;
        }
        match selected {
            Mode::Local => execute(
                &local_steps(),
                &mut Local {
                    entry,
                    bash_major,
                    lines: &recipe.lines,
                },
            ),
            Mode::Scratch => {
                if let Some(temporary) = &recipe.temporary {
                    let signals = match Signals::install() {
                        Ok(signals) => signals,
                        Err(error) => {
                            return Site(entry, recipe.lines.scratch_owner).report(1, error);
                        }
                    };
                    let code = super::in_temporary_directory(&mut Directory {
                        test_git: None,
                        recipe: &recipe,
                        entry,
                        temporary,
                        bash3: bash_major == "3",
                        scratch: PathBuf::new(),
                    });
                    return signals.finish(code);
                }
                let mut command = Command::new("chrono-host-bootstrap");
                command.args(["native-scratch", "run", "/bin/bash"]);
                if let Some(inner) = &recipe.inner {
                    command.arg(&inner.path);
                } else {
                    command.args(["./check.sh", "--native-in-directory"]);
                }
                Site(entry, recipe.lines.scratch_owner).exec(&mut command, bash_major)
            }
            Mode::Native => {
                let Some(scratch) = nonempty("CHRONO_NATIVE_SCRATCH").map(PathBuf::from) else {
                    let reason = recipe
                        .inner
                        .as_ref()
                        .map_or("missing native check directory", |s| s.missing.as_str());
                    return Site(entry, recipe.lines.scratch)
                        .report(1, format_args!("CHRONO_NATIVE_SCRATCH: {reason}"));
                };
                run_native(&recipe, entry, scratch, None, &mut None)
            }
            Mode::Usage => unreachable!(),
        }
    }
}
