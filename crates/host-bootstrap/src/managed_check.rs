//! Phase selection and compiler receipts for supervisor-owned native directories.
use vstd::prelude::*;
verus! {
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseStep { Mkdir, Physical, Product, Tests, Build, Prepare, Test, Library, Sources, Receipts }

pub fn phase_steps(phase:Phase) -> (steps:Vec<PhaseStep>)
    ensures steps@ == match phase {
        Phase::Build=>seq![PhaseStep::Mkdir,PhaseStep::Physical,PhaseStep::Product,
            PhaseStep::Tests,PhaseStep::Build,PhaseStep::Prepare],
        Phase::Verify=>seq![PhaseStep::Mkdir,PhaseStep::Physical,PhaseStep::Build,
            PhaseStep::Test,PhaseStep::Library,PhaseStep::Sources,PhaseStep::Receipts],
        Phase::Native=>seq![PhaseStep::Mkdir,PhaseStep::Physical,PhaseStep::Product,
            PhaseStep::Tests,PhaseStep::Build,PhaseStep::Prepare,PhaseStep::Test,PhaseStep::Library,PhaseStep::Sources],
    },
{
    use self::PhaseStep::*;
    let (prepare,test,verify)=cache_steps(phase);
    let mut steps=Vec::new();
    steps.push(Mkdir);
    steps.push(Physical);
    if prepare {
        steps.push(Product);
        steps.push(Tests);
    }
    steps.push(Build);
    if prepare { steps.push(Prepare); }
    if test {
        steps.push(Test);
        steps.push(Library);
        steps.push(Sources);
    }
    if verify { steps.push(Receipts); }
    steps
}

pub fn phase_name(name:&[u8]) -> (phase:Option<Phase>)
    ensures phase == if name@==b"--native"@ { Some(Phase::Native) }
        else if name@==b"build"@ { Some(Phase::Build) }
        else if name@==b"verify"@ { Some(Phase::Verify) } else { None },
{
    use super::artifact_identity::equal_bytes;
    if equal_bytes(name,b"--native") { Some(Phase::Native) }
    else if equal_bytes(name,b"build") { Some(Phase::Build) }
    else if equal_bytes(name,b"verify") { Some(Phase::Verify) } else { None }
}

pub fn internal_phase(count:usize,first:&[u8]) -> (internal:bool)
    ensures internal == (count==2 && first@==b"--native-in-directory"@),
{ count==2 && super::artifact_identity::equal_bytes(first,b"--native-in-directory") }

pub fn link_owner<F:FnOnce()->u8>(current:&[u8],owner:&[u8],link:F) -> (code:u8)
    requires link.requires(()),
    ensures current@==owner@ ==> code==0,
        current@!=owner@ ==> link.ensures((),code),
{
    if super::artifact_identity::equal_bytes(current,owner) { 0 } else { link() }
}

pub fn install_source<F:FnOnce()->bool>(actions:bool,configured:bool,lookup:F) -> (out:Installer)
    requires lookup.requires(()),
    ensures (out is Hosted)==(actions && configured),
        (out is Mise) ==> !(actions && configured) && lookup.ensures((),true),
        (out is Missing) ==> !(actions && configured) && lookup.ensures((),false),
{
    installer(actions,configured,!(actions && configured) && lookup())
}



pub fn local_seed<'a>(local:bool,path:Option<&'a [u8]>,root:&[u8])
    -> (out:Result<Option<&'a [u8]>,&'static str>)
    ensures match out {
        Ok(None)=>!local,
        Err(e)=>local && path.is_none() && e@=="missing manifest path"@,
        Ok(Some(id))=>local && path.is_some() && ({
            let p=path.unwrap()@;
            id@ == if root.len()<=p.len() && (forall|i:int| 0<=i<root.len() ==> p[i]==root@[i]) {
                p.skip(root.len() as int)
            } else { p }
        }),
    },
{
    if !local { return Ok(None); }
    let Some(path)=path else {return Err("missing manifest path");};
    if super::byte_prefix(path,root) {
        Ok(Some(path.split_at(root.len()).1))
    } else { Ok(Some(path)) }
}

pub fn seed_coverage<F:Fn(usize)->bool>(count:usize,member:F) -> (out:(Coverage,Vec<bool>))
    requires forall|i:usize| i<count ==> member.requires((i,)),
    ensures out.1.len()==count,
        forall|i:usize| i<count ==> member.ensures((i,),out.1@[i as int]),
        (out.0 is Empty)==(count==0),
        (out.0 is Complete)==(count>0 && forall|i:int| 0<=i<count ==> out.1@[i]),
        (out.0 is Missing)==(exists|i:int| 0<=i<count && !out.1@[i]),
{
    let mut flags=Vec::new();
    let mut i=0;
    while i<count
        invariant i<=count, flags.len()==i,
            forall|j:usize| j<count ==> member.requires((j,)),
            forall|j:usize| j<i ==> member.ensures((j,),flags@[j as int]),
        decreases count-i,
    {
        let hit=member(i);
        flags.push(hit);
        i+=1;
    }
    (registration_coverage(&flags),flags)
}

pub fn report_separator<E,W:FnOnce()->Result<(),E>>(first:bool, write:W) -> (out:Result<(),E>)
    requires write.requires(()),
    ensures if first { out == Ok(()) } else { write.ensures((),out) },
{
    if first { Ok(()) } else { write() }
}

pub fn report_unit<W,E,A:FnOnce(W,u8)->Result<(),E>,U:FnOnce(W,u16)->Result<(),E>>(
    writer:W, unit:u16, ascii:A, escape:U,
) -> (out:Result<(),E>)
    requires forall|b:u8| ascii.requires((writer,b)), escape.requires((writer,unit)),
    ensures if unit < 127 { ascii.ensures((writer,unit as u8),out) }
        else { escape.ensures((writer,unit),out) },
{
    match report_byte(unit) {
        Some(byte) => ascii(writer,byte),
        None => escape(writer,unit),
    }
}

pub fn project_edges<T,F:FnOnce(T)>(absent:bool, edges:Option<T>, append:F)
    -> (out:Result<(),&'static str>)
    requires forall|t:T| append.requires((t,)),
    ensures if absent { out == Ok(()) } else { match edges {
        Some(rows) => out == Ok(()) && append.ensures((rows,),()),
        None => out == Err("invalid project_edges"),
    }},
{
    if absent { return Ok(()); }
    let Some(rows) = edges else { return Err("invalid project_edges"); };
    append(rows);
    Ok(())
}

pub fn record_seed<'a,F:FnOnce(&'a [u8])->Result<(),String>>(seed:Result<Option<&'a [u8]>,&str>, append:F)
    -> (out:Result<(),String>)
    requires forall|id:&'a [u8]| append.requires((id,)),
    ensures match seed {
        Err(e) => out.is_err() && out->Err_0@ == e@,
        Ok(None) => out == Ok(()),
        Ok(Some(id)) => append.ensures((id,),out),
    },
{
    match seed { Err(e) => Err(e.to_string()), Ok(None) => Ok(()), Ok(Some(id)) => append(id) }
}

pub fn collect_coverage<F:FnOnce()->Result<(),String>>(kind:Option<&str>, to:Option<&str>, target:&str,
    collect:F) -> (out:Result<(),String>)
    requires collect.requires(()),
    ensures match (kind,to) {
        (Some(k),Some(t)) if k@ == "test-execution"@ && t@ == target@ => collect.ensures((),out),
        _ => out == Ok(()),
    },
{
    if covers(kind,to,target) { collect() } else { Ok(()) }
}

pub fn require_coverage<F:FnOnce()->String>(coverage:Coverage, missing:F) -> (out:Result<(),String>)
    requires missing.requires(()),
    ensures match coverage {
        Coverage::Complete => out == Ok(()),
        Coverage::Empty => out.is_err() && out->Err_0@ == "Cargo reported no local manifests"@,
        Coverage::Missing => out.is_err() && missing.ensures((),out->Err_0),
    },
{
    match coverage {
        Coverage::Complete => Ok(()),
        Coverage::Empty => Err("Cargo reported no local manifests".to_string()),
        Coverage::Missing => Err(missing()),
    }
}

pub fn report_byte(unit:u16) -> (byte:Option<u8>)
    ensures byte.is_some() == (unit<127), byte.is_some() ==> byte.unwrap()==unit,
{
    if unit<127 { Some(unit as u8) } else { None }
}

#[verifier::prophetic]
pub open spec fn complete_at<F: Fn(usize) -> (bool,usize)>(inspect: F, i: usize) -> bool {
    exists|n: usize| n > 0 && #[trigger] inspect.ensures((i,), (true,n))
}

/// The compiler declaration requires a version and revision, and each
/// proof operation needs a nonempty name and at least one declared source.
pub fn compiler_complete<F: Fn(usize) -> (bool,usize)>(
    version: bool, revision: bool, count: usize, inspect: F,
) -> (ok: bool)
    requires forall|i: usize| i < count ==> inspect.requires((i,)),
    ensures ok ==> version && revision && count > 0
        && forall|i: usize| i < count ==> #[trigger] complete_at(inspect, i),
        !ok && version && revision && count > 0 ==> exists|i:usize, named:bool, n:usize|
            i < count && (!named || n == 0) && #[trigger] inspect.ensures((i,), (named,n)),
{
    if !version || !revision || count == 0 { return false; }
    let mut i = 0usize;
    while i < count
        invariant i <= count,
            forall|j: usize| j < count ==> inspect.requires((j,)),
            forall|j: usize| j < i ==> #[trigger] complete_at(inspect, j),
        decreases count - i,
    {
        let (named, sources) = inspect(i);
        if !named || sources == 0 { return false; }
        assert(complete_at(inspect, i));
        i += 1;
    }
    true
}

pub enum CheckPlan { Closure, Split(bool,bool), Bootstrap(bool,bool) }

pub fn compatible(plan: Option<CheckPlan>, temporary: bool, inner: bool, dependencies: bool,
    proofs: usize, sources: usize, consumers: Option<(bool, bool)>) -> (accepted: bool)
    ensures accepted == (plan.is_none() || (!temporary && !inner && !dependencies
        && proofs == 0 && sources > 0 && match plan {
            Some(CheckPlan::Closure) => consumers == Some((true, true)),
            Some(CheckPlan::Split(links, complete)) => consumers.is_none() && links && complete,
            Some(CheckPlan::Bootstrap(binary, complete)) => consumers.is_none() && binary && complete,
            None => true,
        })),
{
    let plan = match plan { None => return true, Some(p) => p };
    if temporary || inner || dependencies || proofs > 0 || sources == 0 { return false; }
    match plan {
        CheckPlan::Closure => matches!(consumers, Some((true, true))),
        CheckPlan::Split(links, complete) => consumers.is_none() && links && complete,
        CheckPlan::Bootstrap(binary, complete) => consumers.is_none() && binary && complete,
    }
}

pub fn collection_args(mut declared: Vec<String>) -> (result: Result<Vec<String>, u8>)
    ensures match result {
        Ok(args) => declared.len() > 1 && args@ == declared@.skip(1),
        Err(code) => declared.len() <= 1 && code == 4,
    },
{
    if declared.len() <= 1 { return Err(4); }
    declared.remove(0);
    Ok(declared)
}

pub fn covers(kind: Option<&str>, destination: Option<&str>, target: &str) -> (matched: bool)
    ensures matched == match (kind, destination) {
        (Some(k), Some(to)) => k@ == "test-execution"@ && to@ == target@,
        _ => false,
    },
{
    match (kind, destination) {
        (Some(k), Some(to)) => super::artifact_identity::equal_text(k, "test-execution")
            && super::artifact_identity::equal_text(to, target),
        _ => false,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase { Native, Build, Verify }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dispatch { MissingScratch, Usage, SplitUsage, Supervisor, Execute }

/// Run this only after dispatching the zero-argument local entry.
/// A phase is recognized exactly when the first remaining argument is a supported token.
pub fn cache_dispatch(internal_pair: bool, has_scratch: bool, phase: Option<Phase>,
                      single: bool, has_target: bool) -> (decision: Dispatch)
    ensures
        (decision is MissingScratch) == (internal_pair && !has_scratch),
        (decision is Usage) == ((!internal_pair || has_scratch) && phase is None),
        (decision is SplitUsage) == ((!internal_pair || has_scratch) && phase is Some &&
            (!single || (!(phase->0 is Native) && !has_target))),
        (decision is Supervisor) == (!internal_pair && phase is Some && single &&
            (phase->0 is Native || has_target)),
        (decision is Execute) == (internal_pair && has_scratch && phase is Some && single &&
            (phase->0 is Native || has_target)),
{
    if internal_pair && !has_scratch { return Dispatch::MissingScratch; }
    let Some(p) = phase else { return Dispatch::Usage; };
    if !single || (!matches!(p, Phase::Native) && !has_target) { Dispatch::SplitUsage }
    else if internal_pair { Dispatch::Execute }
    else { Dispatch::Supervisor }
}

pub fn cache_steps(phase: Phase) -> (steps: (bool, bool, bool))
    ensures
        steps.0 == !(phase is Verify),
        steps.1 == !(phase is Build),
        steps.2 == (phase is Verify),
        steps.2 ==> steps.1,
        steps.0 || steps.1,
{
    match phase {
        Phase::Native => (true, true, false),
        Phase::Build => (true, false, false),
        Phase::Verify => (false, true, true),
    }
}

/// Keys are the closure's ordered predecessor identities. Each flag is derived
/// from membership in the seeds of a test-execution edge to the required target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coverage { Empty, Missing, Complete }

pub fn registration_coverage(covered: &[bool]) -> (result: Coverage)
    ensures
        (result is Empty) == (covered@.len() == 0),
        (result is Complete) == (covered@.len() > 0 &&
            forall|i: int| 0 <= i < covered@.len() ==> covered@[i]),
        (result is Missing) == (exists|i: int| 0 <= i < covered@.len() && !covered@[i]),
{
    if covered.is_empty() { return Coverage::Empty; }
    let mut i = 0;
    while i < covered.len()
        invariant i <= covered.len(),
            forall|k: int| 0 <= k < i ==> covered@[k],
        decreases covered.len() - i,
    {
        if !covered[i] {
            assert(exists|k: int| 0 <= k < covered@.len() && !covered@[k]);
            return Coverage::Missing;
        }
        i += 1;
    }
    Coverage::Complete
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Installer { Hosted, Mise, Missing }

pub fn installer(actions: bool, configured: bool, mise: bool) -> (selected: Installer)
    ensures
        (selected is Hosted) == (actions && configured),
        (selected is Mise) == (!(actions && configured) && mise),
        (selected is Missing) == (!(actions && configured) && !mise),
{
    if actions && configured { Installer::Hosted }
    else if mise { Installer::Mise }
    else { Installer::Missing }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofMode { CacheRun, CandidateRun, Collect }
pub fn proof_mode(candidate: bool) -> (mode: ProofMode)
    ensures (mode is CandidateRun) == candidate,
        (mode is CacheRun) == !candidate,
{
    if candidate { ProofMode::CandidateRun } else { ProofMode::CacheRun }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Receipt<T> { Missing, Run(T), Collect, Project }

pub fn receipt<T>(mode: ProofMode, candidate: bool, source: Option<T>) -> (request: Receipt<T>)
    ensures match source {
        None => request is Missing,
        Some(first) => request == if !(mode is Collect) { Receipt::Run(first) }
            else if candidate { Receipt::Project } else { Receipt::Collect },
    },
{
    match source {
        None => Receipt::Missing,
        Some(first) if !matches!(mode,ProofMode::Collect) => Receipt::Run(first),
        Some(_) if candidate => Receipt::Project,
        Some(_) => Receipt::Collect,
    }
}

/// Failed projection always fails collection, even when the verifier exited zero.
pub fn projected<E>(code: u8, result: Result<(),E>) -> (out: (u8,Option<E>))
    ensures match result {
        Ok(()) => out == (code,None),
        Err(error) => out.0 == 1 && out.1 == if code == 0 { Some(error) } else { None },
    },
{
    match result {
        Ok(()) => (code,None),
        Err(error) => (1, if code == 0 { Some(error) } else { None }),
    }
}

#[derive(Debug,PartialEq,Eq)]
pub enum Diagnostic { Quiet, Verifier, Candidate, Required }

pub fn proof_outcome(mode: ProofMode, candidate: bool, code: u8) -> (out: (u8,Diagnostic))
    ensures out.0 == if mode is CandidateRun || code == 0 { code } else { 1u8 },
        (out.1 is Quiet) == (code == 0 || mode is CandidateRun),
        (out.1 is Verifier) == (code != 0 && mode is CacheRun),
        (out.1 is Candidate) == (code != 0 && mode is Collect && candidate),
        (out.1 is Required) == (code != 0 && mode is Collect && !candidate),
{
    let status = proof_code(mode,code);
    let report = if status == 0 { Diagnostic::Quiet } else {
        match mode {
            ProofMode::CandidateRun => Diagnostic::Quiet,
            ProofMode::CacheRun => Diagnostic::Verifier,
            ProofMode::Collect if candidate => Diagnostic::Candidate,
            ProofMode::Collect => Diagnostic::Required,
        }
    };
    (status,report)
}

/// A failed Cache prove command and a failed collect pipeline are mapped to 1.
/// Candidate proof engine failures are passed through. The argument to Collect
/// is the pipeline's return code, including failure of the projection step.
pub fn proof_code(mode: ProofMode, code: u8) -> (out: u8)
    ensures
        (out == 0) == (code == 0),
        mode is CandidateRun ==> out == code,
        !(mode is CandidateRun) && code != 0 ==> out == 1,
{
    if code == 0 || matches!(mode, ProofMode::CandidateRun) { code } else { 1 }
}
}

#[cfg(not(verus_keep_ghost))]
pub mod recipe {
    use serde::Deserialize;
    use std::path::PathBuf;
    #[derive(Deserialize)]
    #[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Managed {
        Split(Split),
        Closure(Registration),
        Bootstrap(Bootstrap),
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Bootstrap {
        pub binary: String,
        pub select_bin: usize,
        pub compiler: Compiler,
    }

    // The CLI emits the original JSON. Preserve its field order and match the
    // one-line, ASCII-escaped result consumed by the existing native checks.
    struct ReportFormat;
    use std::io::{self, Write};
    impl serde_json::ser::Formatter for ReportFormat {
        // verus-boundary 35fba0fe7a29d160e23e93cef6e6accf1fc2f1ce6e137facb61daf141bbb4817 Write the native JSON object delimiter through report_separator.
        fn begin_object_key<W: ?Sized + Write>(
            &mut self,
            writer: &mut W,
            first: bool,
        ) -> io::Result<()> {
            super::report_separator(first, || writer.write_all(b", "))
        }
        // verus-boundary a4b8dc115d22b8c27de8b8b9b90e3286d22d1d338e5476c15663ab0f49b476d3 Write the native report key separator.
        fn begin_object_value<W: ?Sized + Write>(&mut self, writer: &mut W) -> io::Result<()> {
            writer.write_all(b": ")
        }
        // verus-boundary 1488b3bcd5d747069f0d7f7d213cf0f9226f4595bfd9ffa08ab3f71652468ed9 Write the native JSON array delimiter through report_separator.
        fn begin_array_value<W: ?Sized + Write>(
            &mut self,
            writer: &mut W,
            first: bool,
        ) -> io::Result<()> {
            super::report_separator(first, || writer.write_all(b", "))
        }
        // verus-boundary 3591ecbea4c996c5a6efd4901e70bf9c926761b5c00e22566bd458656a1236ce Supply UTF-16 units to report_unit and write the selected ASCII byte or escape.
        fn write_string_fragment<W: ?Sized + Write>(
            &mut self,
            writer: &mut W,
            fragment: &str,
        ) -> io::Result<()> {
            for unit in fragment.encode_utf16() {
                super::report_unit(
                    &mut *writer,
                    unit,
                    |w, b| w.write_all(&[b]),
                    |w, u| write!(w, "\\u{u:04x}"),
                )?;
            }
            Ok(())
        }
    }

    // verus-boundary 4453bc5b9c160f30c9f3cee8f521b01d600ff49db10a35acd4a6c8ef2d73c6ad Deserialize the original verifier report and serialize its verification-results field to stdout.
    pub fn project(bytes: &[u8]) -> Result<(), String> {
        use serde::Serialize;
        #[derive(Deserialize)]
        struct Report {
            // Deserialize directly from JSON into the existing ordered map type.
            #[serde(rename = "verification-results")]
            result: serde_yaml_ng::Value,
        }
        let report: Report = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        let mut stdout = io::stdout().lock();
        report
            .result
            .serialize(&mut serde_json::Serializer::with_formatter(
                &mut stdout,
                ReportFormat,
            ))
            .map_err(|e| e.to_string())?;
        writeln!(stdout).map_err(|e| e.to_string())
    }

    // verus-boundary 5f58d5ab1a1f4266b58e7a4e5aade161389acf2228713b3248df9626f29f4556 Read units.json and supply the bootstrap vector to collection_args, preserving I/O and decode diagnostics.
    pub fn declaration() -> Result<Vec<String>, u8> {
        #[derive(Deserialize)]
        struct Units {
            collection: Collection,
        }
        #[derive(Deserialize)]
        struct Collection {
            bootstrap: Vec<String>,
        }
        let file = ".chrono-harness/ci/units.json";
        let units: Units = serde_json::from_slice(&std::fs::read(file).map_err(|e| {
            eprintln!("{file}: {e}");
            2u8
        })?)
        .map_err(|e| {
            eprintln!("{file}: {e}");
            5u8
        })?;
        super::collection_args(units.collection.bootstrap)
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Split {
        pub owner: String,
        pub links: Vec<String>,
        pub mkdir: usize,
        pub physical: usize,
        pub no_run: usize,
        pub readlink: usize,
        pub link: usize,
        pub compiler: Compiler,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Compiler {
        pub run: usize,
        pub collect: usize,
        pub version: String,
        pub revision: String,
        pub roots: Vec<Root>,
    }
    impl Compiler {
        // verus-boundary 8a654a7c85df1404a2d1187119f58a5ec5ee49c59b59b286af6cee0f29977d70 Expose the decoded version, revision and per-root observations to compiler_complete.
        pub fn complete(&self) -> bool {
            super::compiler_complete(
                !self.version.is_empty(),
                !self.revision.is_empty(),
                self.roots.len(),
                |index| {
                    let root = &self.roots[index];
                    (!root.operation.is_empty(), root.sources.len())
                },
            )
        }
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Root {
        pub operation: String,
        pub sources: Vec<PathBuf>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Registration {
        pub fixture: PathBuf,
        pub fixture_fmt: usize,
        pub metadata: usize,
        pub closure: usize,
        pub target: String,
        pub mkdir: usize,
        pub link_git: usize,
        pub link_cli: usize,
        pub test_cli: String,
        pub source_failure: String,
    }

    impl Registration {
        // verus-boundary 3b8c9e27e73837863f995c46ae59a143097bf0c664dcc26a7cc732cf30cb4fdd Decode Cargo and FILEMAP JSON and serialize project_edges and validated local_seed rows via record_seed.
        pub fn request(&self, metadata: &[u8]) -> Result<Vec<u8>, String> {
            use serde_json::{Value, json};
            let cargo: Value = serde_json::from_slice(metadata).map_err(|e| e.to_string())?;
            let map: Value = serde_json::from_slice(
                &std::fs::read(".chrono-harness/FILEMAP.json").map_err(|e| e.to_string())?,
            )
            .map_err(|e| e.to_string())?;
            let mut edges = Vec::new();
            for file in map["files"].as_array().ok_or("missing files")? {
                let path = file["path"].as_str().ok_or("missing path")?;
                for edge in file["edges"].as_array().ok_or("missing file edges")? {
                    let mut object = edge.as_object().ok_or("invalid file edge")?.clone();
                    object.insert("from".into(), json!(format!("file:{path}")));
                    edges.push(Value::Object(object));
                }
            }
            super::project_edges(
                map["project_edges"].is_null(),
                map["project_edges"].as_array(),
                |rows| edges.extend_from_slice(rows),
            )?;
            let root = format!(
                "{}/",
                std::env::current_dir()
                    .map_err(|e| e.to_string())?
                    .display()
            );
            let mut seeds = Vec::new();
            for package in cargo["packages"].as_array().ok_or("missing packages")? {
                super::record_seed(
                    super::local_seed(
                        package["source"].is_null(),
                        package["manifest_path"].as_str().map(str::as_bytes),
                        root.as_bytes(),
                    ),
                    |bytes| {
                        let id = std::str::from_utf8(bytes).map_err(|e| e.to_string())?;
                        seeds.push(json!({"id":id,"node":format!("file:{id}"),"reference":id,"reason":"local Cargo package"}));
                        Ok(())
                    },
                )?;
            }
            let mut bytes = serde_json::to_vec(
                &json!({"base":[],"candidate":edges,"seeds":seeds,"reachable_only":false}),
            )
            .map_err(|e| e.to_string())?;
            bytes.push(b'\n');
            Ok(bytes)
        }

        // verus-boundary 6509b6c555ffbceb70b5aa5e99b0e773f217ee6eefd2bfe689ee1d73be0e9a43 Read graph JSON and set membership for collect_coverage, seed_coverage and require_coverage.
        pub fn assess(&self, data: &[u8]) -> Result<(), String> {
            use super::seed_coverage;
            use std::collections::BTreeSet;
            let reply: serde_json::Value =
                serde_json::from_slice(data).map_err(|e| e.to_string())?;
            let closure = &reply["closure"];
            let names = closure["predecessors"]
                .as_object()
                .ok_or("missing predecessors")?
                .keys()
                .collect::<BTreeSet<_>>();
            let mut covered = BTreeSet::new();
            for item in closure["traversed"].as_array().ok_or("missing traversed")? {
                super::collect_coverage(
                    item["edge"]["kind"].as_str(),
                    item["edge"]["to"].as_str(),
                    &self.target,
                    || {
                        for seed in item["seeds"].as_array().ok_or("missing seeds")? {
                            covered.insert(seed.as_str().ok_or("invalid seed")?);
                        }
                        Ok(())
                    },
                )?;
            }
            let names = names.into_iter().collect::<Vec<_>>();
            let (coverage, flags) =
                seed_coverage(names.len(), |i| covered.contains(names[i].as_str()));
            super::require_coverage(coverage, || {
                let missing = names
                    .into_iter()
                    .zip(flags)
                    .filter_map(|(name, ok)| (!ok).then_some(name.as_str()))
                    .collect::<Vec<_>>();
                format!(
                    "E_INPUT_UNDECLARED: local Cargo manifests missing a registered path to {}: {}",
                    self.target,
                    missing.join(", ")
                )
            })
        }
    }
}
