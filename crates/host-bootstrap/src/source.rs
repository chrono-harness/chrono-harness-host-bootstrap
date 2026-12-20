//! 当前候选的 Git 观察；不执行历史程序，观察失败保留错误及已取得的字段。
#[cfg(verus_keep_ghost)]
use super::artifact_identity;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::SourceObservation;

verus! {
pub fn exact_tree(line: &[u8], tree: &[u8]) -> (matches: bool)
    ensures matches == (line@ == tree@.push(10u8)),
{
    if line.len() == 0 || line.len() - 1 != tree.len() { return false; }
    let (bytes, end) = line.split_at(tree.len());
    let matches = end[0] == 10 && artifact_identity::equal_bytes(bytes, tree);
    proof {
        assert(line@.take(tree.len() as int) =~= bytes@);
        assert(line@ == bytes@.push(end[0]));
        assert(tree@.push(10u8).take(tree.len() as int) =~= tree@);
    }
    matches
}

pub fn fixed_observation(commit: String, tree: String) -> (out: SourceObservation)
    ensures out.commit == Some(commit), out.tree == Some(tree),
        out.dirty == Some(false), out.error.is_none(),
{
    SourceObservation { commit: Some(commit), tree: Some(tree), dirty: Some(false), error: None }
}

/// A failed observation keeps precisely the prefix already obtained from Git.
pub fn observe_source<T, D, H>(identity: Result<String, String>, tree: T, dirty: D, head: H)
    -> (out: SourceObservation)
    where T: FnOnce(&String) -> Result<String,String>,
          D: FnOnce() -> Result<bool,String>,
          H: FnOnce() -> Result<String,String>,
    requires forall|s: &String| tree.requires((s,)), dirty.requires(()), head.requires(()),
    ensures match identity {
        Err(e) => out.commit.is_none() && out.tree.is_none() && out.dirty.is_none() && out.error == Some(e),
        Ok(commit) => out.commit == Some(commit) && match out.tree {
            None => out.dirty.is_none() && out.error.is_some()
                && tree.ensures((&commit,), Err::<String,String>(out.error.unwrap())),
            Some(t) => tree.ensures((&commit,), Ok::<String,String>(t)) && match out.dirty {
                None => out.error.is_some() && dirty.ensures((), Err::<bool,String>(out.error.unwrap())),
                Some(d) => dirty.ensures((), Ok::<bool,String>(d)) && match out.error {
                    None => exists|last:String| #[trigger] head.ensures((), Ok::<String,String>(last)) && last@ == commit@,
                    Some(e) => head.ensures((), Err::<String,String>(e))
                        || (e@ == "source HEAD changed during observation"@
                            && exists|last:String| #[trigger] head.ensures((), Ok::<String,String>(last)) && last@ != commit@),
                },
            },
        },
    },
{
    let mut result = SourceObservation { commit: None, tree: None, dirty: None, error: None };
    let commit = match identity {
        Ok(c) => c,
        Err(e) => { result.error = Some(e); return result; }
    };
    let observed = tree(&commit);
    result.tree = match observed {
        Ok(t) => Some(t),
        Err(e) => { result.commit = Some(commit); result.error = Some(e); return result; }
    };
    result.dirty = match dirty() {
        Ok(d) => Some(d),
        Err(e) => { result.commit = Some(commit); result.error = Some(e); return result; }
    };
    result.error = match head() {
        Err(e) => Some(e),
        Ok(last) => if artifact_identity::equal_text(&last, &commit) {
            None
        } else { Some("source HEAD changed during observation".to_string()) },
    };
    result.commit = Some(commit);
    result
}

/// Select the blob from Git's parsed ls-tree record for this declared path.
pub fn regular_blob<'a>(fields: &[&'a str], name: &str, declared: &str) -> (blob: Option<&'a str>)
    ensures
        blob.is_some() == (fields@.len() == 3
            && (fields@[0]@ == "100644"@ || fields@[0]@ == "100755"@)
            && fields@[1]@ == "blob"@ && name@ == declared@
            && artifact_identity::oid(vstd::utf8::encode_utf8(fields@[2]@))),
        blob.is_some() ==> blob.unwrap() == fields@[2],
{
    if fields.len() == 3 &&
        (artifact_identity::equal_text(fields[0], "100644") || artifact_identity::equal_text(fields[0], "100755"))
        && artifact_identity::equal_text(fields[1], "blob")
        && artifact_identity::equal_text(name, declared)
        && artifact_identity::valid_oid(fields[2].as_bytes())
    {
        Some(fields[2])
    } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::bindings::{self, Environment};
#[cfg(not(verus_keep_ghost))]
use crate::files::resolve_program;
#[cfg(not(verus_keep_ghost))]
pub use crate::verified_bindings::{
    SourceIdentity, SourceObservation, SourceState, source_identity,
};
#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::OsStr,
    path::{Path, PathBuf},
};

/// 候选 Git 只读取明确固定的提交数据；不执行 producer 的程序，也不读漂移 HEAD。
#[cfg(not(verus_keep_ghost))]
pub struct Committed<'a> {
    root: &'a Path,
    environment: &'a Environment,
    git: PathBuf,
    commit: String,
    tree: String,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Committed<'a> {
    // verus-boundary 27bd9d855440f4109def8832814457628ca19b1ad8c5d4f130b77b8ea60da852 Resolve the native Git path and pass rev-parse bytes to immutable_producer and exact_tree.
    pub fn new(
        root: &'a Path,
        environment: &'a Environment,
        commit: &str,
        tree: &str,
    ) -> Result<Self, String> {
        if !crate::verified_bindings::immutable_producer(commit.as_bytes(), tree.as_bytes()) {
            return Err("immutable producer commit and tree are required".into());
        }
        let search = environment
            .get(OsStr::new("PATH"))
            .map(|value| value.to_str().ok_or("non UTF-8 PATH"))
            .transpose()?;
        let git = resolve_program(root, "git", search)?;
        let reader = Self {
            root,
            environment,
            git,
            commit: commit.into(),
            tree: tree.into(),
        };
        let observed = reader.query(&["rev-parse", "--verify", &format!("{commit}^{{tree}}")])?;
        if !exact_tree(&observed, tree.as_bytes()) {
            return Err("immutable producer tree differs".into());
        }
        Ok(reader)
    }

    // verus-boundary dcd1a307fc53e139b2dd6e3236b4b6dc1e8356f54b082c4f0fd63f8c69652d49 Execute literal Git reads in the sanitized environment, mapping output_bytes into OS diagnostics.
    fn query(&self, args: &[&str]) -> Result<Vec<u8>, String> {
        let mut command = bindings::command(
            self.root,
            &self.git,
            &[
                "--no-optional-locks",
                "--no-replace-objects",
                "--literal-pathspecs",
            ],
            self.environment,
        )?;
        command
            .args(args)
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE");
        let output = command.output().map_err(|error| error.to_string())?;
        crate::execution::output_bytes(output.status.success(), output.stdout, output.stderr)
            .map_err(|stderr| {
                format!(
                    "immutable producer Git failed: {}: {}",
                    output.status,
                    String::from_utf8_lossy(&stderr)
                )
            })
    }

    // verus-boundary d3e8871fb602aff2f749ca578a54c307048460364255f58ae37efeacb506622b Own the two fixed identifiers for fixed_observation.
    pub fn observation(&self) -> SourceObservation {
        fixed_observation(self.commit.clone(), self.tree.clone())
    }

    // verus-boundary d858e69ac4a634f6624559f3201e77bed89efa7421f7fe1637da96f3ee8013c3 Decode the NUL-terminated ls-tree entry for host_path and regular_blob before reading its Git blob.
    pub fn read(&self, declared: &str) -> Result<Vec<u8>, String> {
        if !crate::verified_bindings::host_path(declared.as_bytes(), b"") {
            return Err(format!("invalid immutable producer path: {declared}"));
        }
        // 核固定 Git 对象的文件类型；当前工作树的删除、改写或符号链接不参与原件读取。
        let listing = self.query(&["ls-tree", "-z", &self.commit, "--", declared])?;
        let record = listing
            .strip_suffix(&[0])
            .ok_or("missing immutable producer file")?;
        let record = std::str::from_utf8(record).map_err(|error| error.to_string())?;
        let (metadata, name) = record
            .split_once('\t')
            .ok_or("invalid immutable producer file record")?;
        let fields: Vec<_> = metadata.split_ascii_whitespace().collect();
        let blob = regular_blob(&fields, name, declared)
            .ok_or_else(|| format!("immutable producer input is not a regular file: {declared}"))?;
        self.query(&["cat-file", "blob", blob])
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 60e3046a47703fc5ba3482c392b3d498e747a97cd15d2cefed84c4775ccb5ed5 Observe canonical root and Git output through callbacks to observe_source.
pub fn observe(root: &Path, environment: &Environment) -> SourceObservation {
    let resolve = || -> Result<PathBuf, String> {
        let path = environment
            .get(OsStr::new("PATH"))
            .map(|value| value.to_str().ok_or("non UTF-8 PATH"))
            .transpose()?;
        resolve_program(root, "git", path)
    };
    let git = resolve();
    let read = |args: &[&str]| -> Result<String, String> {
        let git = git.as_ref().map_err(Clone::clone)?;
        let mut command = bindings::command(
            root,
            git,
            &["--no-optional-locks", "--no-replace-objects"],
            environment,
        )?;
        command
            .args(args)
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE");
        bindings::output_text(
            command.output().map_err(|error| error.to_string())?,
            "source Git",
        )
    };
    let identity = (|| -> Result<String, String> {
        let identity = read(&["rev-parse", "--show-toplevel", "--verify", "HEAD"])?;
        let (source_root, commit) = identity
            .rsplit_once('\n')
            .ok_or("missing source root/commit")?;
        if std::fs::canonicalize(source_root).map_err(|error| error.to_string())? != root {
            return Err("host root is not the Git source root".into());
        }
        Ok(commit.into())
    })();
    observe_source(
        identity,
        |commit| read(&["rev-parse", "--verify", &format!("{commit}^{{tree}}")]),
        || {
            read(&[
                "status",
                "--porcelain=v1",
                "--untracked-files=normal",
                "--ignore-submodules=none",
            ])
            .map(|status| !status.is_empty())
        },
        || read(&["rev-parse", "--verify", "HEAD"]),
    )
}
