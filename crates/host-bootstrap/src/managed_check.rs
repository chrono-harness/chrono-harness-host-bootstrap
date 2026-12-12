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
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Root {
        pub operation: String,
        pub sources: Vec<PathBuf>,
    }
}
