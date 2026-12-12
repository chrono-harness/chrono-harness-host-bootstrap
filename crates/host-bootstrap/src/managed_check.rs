//! Phase selection and compiler receipts for supervisor-owned native directories.
use vstd::prelude::*;
verus! {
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
        fn begin_object_key<W: ?Sized + Write>(
            &mut self,
            writer: &mut W,
            first: bool,
        ) -> io::Result<()> {
            if first {
                Ok(())
            } else {
                writer.write_all(b", ")
            }
        }
        fn begin_object_value<W: ?Sized + Write>(&mut self, writer: &mut W) -> io::Result<()> {
            writer.write_all(b": ")
        }
        fn begin_array_value<W: ?Sized + Write>(
            &mut self,
            writer: &mut W,
            first: bool,
        ) -> io::Result<()> {
            if first {
                Ok(())
            } else {
                writer.write_all(b", ")
            }
        }
        fn write_string_fragment<W: ?Sized + Write>(
            &mut self,
            writer: &mut W,
            fragment: &str,
        ) -> io::Result<()> {
            for unit in fragment.encode_utf16() {
                if unit < 0x7f {
                    writer.write_all(&[unit as u8])?;
                } else {
                    write!(writer, "\\u{unit:04x}")?;
                }
            }
            Ok(())
        }
    }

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
        let arguments = units
            .collection
            .bootstrap
            .into_iter()
            .skip(1)
            .collect::<Vec<_>>();
        if arguments.is_empty() {
            Err(4)
        } else {
            Ok(arguments)
        }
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
        pub fn complete(&self) -> bool {
            !self.version.is_empty()
                && !self.revision.is_empty()
                && !self.roots.is_empty()
                && self
                    .roots
                    .iter()
                    .all(|root| !root.operation.is_empty() && !root.sources.is_empty())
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
            if !map["project_edges"].is_null() {
                edges.extend_from_slice(
                    map["project_edges"]
                        .as_array()
                        .ok_or("invalid project_edges")?,
                );
            }
            let root = format!(
                "{}/",
                std::env::current_dir()
                    .map_err(|e| e.to_string())?
                    .display()
            );
            let mut seeds = Vec::new();
            for package in cargo["packages"].as_array().ok_or("missing packages")? {
                if package["source"].is_null() {
                    let path = package["manifest_path"]
                        .as_str()
                        .ok_or("missing manifest path")?;
                    let id = path.strip_prefix(&root).unwrap_or(path);
                    seeds.push(json!({"id":id,"node":format!("file:{id}"),"reference":id,"reason":"local Cargo package"}));
                }
            }
            let mut bytes = serde_json::to_vec(
                &json!({"base":[],"candidate":edges,"seeds":seeds,"reachable_only":false}),
            )
            .map_err(|e| e.to_string())?;
            bytes.push(b'\n');
            Ok(bytes)
        }

        pub fn assess(&self, data: &[u8]) -> Result<(), String> {
            use super::{Coverage, registration_coverage};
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
                if item["edge"]["kind"] == "test-execution" && item["edge"]["to"] == self.target {
                    for seed in item["seeds"].as_array().ok_or("missing seeds")? {
                        covered.insert(seed.as_str().ok_or("invalid seed")?);
                    }
                }
            }
            let flags = names
                .iter()
                .map(|name| covered.contains(name.as_str()))
                .collect::<Vec<_>>();
            match registration_coverage(&flags) {
                Coverage::Complete => Ok(()),
                Coverage::Empty => Err("Cargo reported no local manifests".into()),
                Coverage::Missing => {
                    let missing = names
                        .into_iter()
                        .zip(flags)
                        .filter_map(|(name, ok)| (!ok).then_some(name.as_str()))
                        .collect::<Vec<_>>();
                    Err(format!(
                        "E_INPUT_UNDECLARED: local Cargo manifests missing a registered path to {}: {}",
                        self.target,
                        missing.join(", ")
                    ))
                }
            }
        }
    }
}
