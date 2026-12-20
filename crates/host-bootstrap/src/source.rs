//! 当前候选的 Git 观察；不执行历史程序，观察失败保留错误及已取得的字段。
#[cfg(verus_keep_ghost)]
use super::artifact_identity;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{SourceObservation, immutable_producer};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::immutable_producer;

verus! {
pub fn committed_reader<R,F:FnOnce()->Result<R,String>,Q:FnOnce(&R)->Result<Vec<u8>,String>>(
    commit:&[u8], tree:&[u8], open:F, query:Q,
) -> (out:Result<R,String>)
    requires open.requires(()), forall|r:&R| query.requires((r,)),
    ensures if !artifact_identity::oid(commit@) || !artifact_identity::oid(tree@) {
        out.is_err() && out->Err_0@ == "immutable producer commit and tree are required"@
    } else {
        match out {
            Ok(r) => open.ensures((),Ok::<R,String>(r))
                && exists|line:Vec<u8>| #[trigger] query.ensures((&r,),Ok::<Vec<u8>,String>(line))
                    && line@ == tree@.push(10u8),
            Err(e) => open.ensures((),Err::<R,String>(e))
                || exists|r:R| #[trigger] open.ensures((),Ok::<R,String>(r))
                    && (query.ensures((&r,),Err::<Vec<u8>,String>(e))
                    || (e@ == "immutable producer tree differs"@ &&
                        exists|line:Vec<u8>| #[trigger] query.ensures((&r,),Ok::<Vec<u8>,String>(line))
                            && line@ != tree@.push(10u8))),
        }
    },
{
    if !immutable_producer(commit,tree) {
        return Err("immutable producer commit and tree are required".to_string());
    }
    let reader = open()?;
    let observed = query(&reader)?;
    if !exact_tree(observed.as_slice(),tree) {
        return Err("immutable producer tree differs".to_string());
    }
    Ok(reader)
}

pub fn tree_record(listing:&[u8]) -> (out:Result<&[u8],&'static str>)
    ensures if listing.len() > 0 && listing[listing.len()-1] == 0 {
        out.is_ok() && out->Ok_0@ == listing@.take(listing.len()-1)
    } else { out.is_err() && out->Err_0@ == "missing immutable producer file"@ },
{
    if listing.len() == 0 || listing[listing.len()-1] != 0 {
        return Err("missing immutable producer file");
    }
    Ok(listing.split_at(listing.len()-1).0)
}

pub fn read_blob<'a,F:FnOnce(&'a str)->Result<Vec<u8>,String>>(
    fields:&[&'a str], name:&str, declared:&str, read:F,
) -> (out:Result<Vec<u8>,String>)
    requires forall|s:&'a str| read.requires((s,)),
    ensures if fields.len() == 3 && (fields[0]@ == "100644"@ || fields[0]@ == "100755"@)
        && fields[1]@ == "blob"@ && name@ == declared@
        && artifact_identity::oid(vstd::utf8::encode_utf8(fields[2]@)) {
        read.ensures((fields[2],),out)
    } else { out.is_err() &&
        out->Err_0@ == "immutable producer input is not a regular file: "@ + declared@ },
{
    let Some(blob) = regular_blob(fields,name,declared) else {
        let mut message = "immutable producer input is not a regular file: ".to_string();
        message.push_str(declared);
        return Err(message);
    };
    read(blob)
}

pub fn source_commit<'a,F:FnOnce(&'a str)->Result<bool,String>>(
    identity:Option<(&'a str,&str)>, matches:F,
) -> (out:Result<String,String>)
    requires forall|s:&'a str| matches.requires((s,)),
    ensures match identity {
        None => out.is_err() && out->Err_0@ == "missing source root/commit"@,
        Some((root,commit)) => match out {
            Ok(c) => c@ == commit@ && matches.ensures((root,),Ok::<bool,String>(true)),
            Err(e) => matches.ensures((root,),Err::<bool,String>(e))
                || (matches.ensures((root,),Ok::<bool,String>(false))
                    && e@ == "host root is not the Git source root"@),
        },
    },
{
    let Some((root,commit)) = identity else { return Err("missing source root/commit".to_string()); };
    if !matches(root)? { return Err("host root is not the Git source root".to_string()); }
    Ok(commit.to_string())
}

pub fn dirty_status(status:String) -> (dirty:bool)
    ensures dirty == (status@.len() > 0),
{ !status.is_empty() }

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
    // verus-boundary 2a86dea4d0ca2a2a9204fa14131a3caf68a8f26277e31080c11a4a853a8e616a Resolve the native Git executable and supply the rev-parse observation to committed_reader.
    pub fn new(
        root: &'a Path,
        environment: &'a Environment,
        commit: &str,
        tree: &str,
    ) -> Result<Self, String> {
        committed_reader(
            commit.as_bytes(),
            tree.as_bytes(),
            || {
                let search = environment
                    .get(OsStr::new("PATH"))
                    .map(|value| value.to_str().ok_or("non UTF-8 PATH"))
                    .transpose()?;
                Ok(Self {
                    root,
                    environment,
                    git: resolve_program(root, "git", search)?,
                    commit: commit.into(),
                    tree: tree.into(),
                })
            },
            |reader| reader.query(&["rev-parse", "--verify", &format!("{commit}^{{tree}}")]),
        )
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

    // verus-boundary 078e81adc11215e7b5327c8ee6119e6edddfce5b90f355a425aabf31fbdaf6d5 Query ls-tree via declared_path and decode the tree_record fields for read_blob before invoking cat-file.
    pub fn read(&self, declared: &str) -> Result<Vec<u8>, String> {
        let listing = crate::profile::declared_path(
            declared.as_bytes(),
            b"",
            || self.query(&["ls-tree", "-z", &self.commit, "--", declared]),
            || format!("invalid immutable producer path: {declared}"),
        )?;
        let record = tree_record(&listing)?;
        let record = std::str::from_utf8(record).map_err(|error| error.to_string())?;
        let (metadata, name) = record
            .split_once('\t')
            .ok_or("invalid immutable producer file record")?;
        let fields: Vec<_> = metadata.split_ascii_whitespace().collect();
        read_blob(&fields, name, declared, |blob| {
            self.query(&["cat-file", "blob", blob])
        })
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a1616f4815eb51bcd3bda72885623b200111434abba2f2fe52da006b85127b79 Supply canonical path equality and Git output to source_commit, dirty_status and observe_source.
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
        source_commit(identity.rsplit_once('\n'), |source_root| {
            std::fs::canonicalize(source_root)
                .map(|canonical| canonical == root)
                .map_err(|error| error.to_string())
        })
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
            .map(dirty_status)
        },
        || read(&["rev-parse", "--verify", "HEAD"]),
    )
}
