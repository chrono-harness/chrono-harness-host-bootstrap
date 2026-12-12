//! Bind a green-template checkout to its own GitHub identity and selected products.
#[cfg(verus_keep_ghost)]
use super::byte_prefix;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::byte_prefix;
use vstd::prelude::*;

verus! {
pub fn stage_component_recipe(has_recipe: bool, hosted: bool) -> (stage: bool)
    ensures stage == (has_recipe && hosted),
{ has_recipe && hosted }

pub fn use_component_arguments(enabled: bool, count: usize) -> (selected: bool)
    ensures selected == (enabled && count > 0),
{ enabled && count > 0 }

pub fn fixed_output_status(mac: bool, cleanup_trap: bool, failure: u8) -> (status: u8)
    ensures status == if mac && cleanup_trap { 0u8 } else { failure },
{
    if mac && cleanup_trap { 0 } else { failure }
}

pub fn ci_recipe_substitution(replace_existing_query: bool) -> (prefix: &'static str)
    ensures prefix@ == if replace_existing_query {
        r#"s|url = "\(https://github\.com/[^?" ]*\)\(\?[^"]*\)\{0,1\}"|url = "\1?request="#@
    } else {
        r#"s|url = "\(https://github\.com/[^"]*\)"|url = "\1?request="#@
    },
{
    if replace_existing_query {
        r#"s|url = "\(https://github\.com/[^?" ]*\)\(\?[^"]*\)\{0,1\}"|url = "\1?request="#
    } else {
        r#"s|url = "\(https://github\.com/[^"]*\)"|url = "\1?request="#
    }
}

pub fn use_component_output(hosted: bool, mapped: bool) -> (used: bool)
    ensures used == (hosted && mapped),
{ hosted && mapped }

pub fn component_recipe_prefix(plain_urls: bool, replace_query: bool) -> (prefix: &'static str)
    ensures prefix@ == if plain_urls {
        r#"s|url = "\(https://github\.com/[^"?#]*\)"|url = "\1?request="#@
    } else if replace_query {
        r#"s|url = "\(https://github\.com/[^?" ]*\)\(\?[^"]*\)\{0,1\}"|url = "\1?request="#@
    } else {
        r#"s|url = "\(https://github\.com/[^"]*\)"|url = "\1?request="#@
    },
{
    if plain_urls {
        r#"s|url = "\(https://github\.com/[^"?#]*\)"|url = "\1?request="#
    } else {
        ci_recipe_substitution(replace_query)
    }
}

pub fn needs_coreutils(enabled: bool, mac: bool, unit_ci: bool, available: bool) -> (needed: bool)
    ensures needed == (enabled && mac && unit_ci && !available),
{ enabled && mac && unit_ci && !available }

/// The hosted shells attribute a missing multiline command to different lines.
pub fn filter_error_line(mac: bool, start: u32, end: u32) -> (line: u32)
    ensures line == if mac { end } else { start },
{ if mac { end } else { start } }

/// The hosted shell requires a literal prefix and suffix separated by a wildcard.
/// Wildcard matching in a shell case also admits slashes and an empty middle.
pub fn component_path(path: &[u8], prefix: &[u8], suffix: &[u8]) -> (ok: bool)
    ensures ok == (prefix@.len() + suffix@.len() <= path@.len()
        && path@.take(prefix@.len() as int) == prefix@
        && path@.skip(path@.len() as int - suffix@.len() as int) == suffix@),
{
    if prefix.len() > path.len() || suffix.len() > path.len() - prefix.len() {
        return false;
    }
    let start = path.len() - suffix.len();
    let head = byte_prefix(path, prefix);
    let tail = byte_prefix(&path[start..], suffix);
    proof {
        assert(head == (path@.take(prefix@.len() as int) =~= prefix@));
        assert(tail == (path@.skip(start as int) =~= suffix@));
    }
    head && tail
}

/// Shell command substitution removes every trailing line feed and preserves other bytes.
pub fn command_path_end(bytes: &[u8]) -> (end: usize)
    ensures end <= bytes.len(),
        end > 0 ==> bytes@[end - 1] != 10,
        forall|i: int| end <= i < bytes.len() ==> bytes@[i] == 10,
{
    let mut end = bytes.len();
    while end > 0 && bytes[end - 1] == 10
        invariant end <= bytes.len(), forall|i: int| end <= i < bytes.len() ==> bytes@[i] == 10,
        decreases end,
    {
        end -= 1;
    }
    end
}

/// Preserve the platform shell status for failed command lookup.
pub fn missing_command_status(missing: bool, macos: bool) -> (code: u8)
    ensures code == if missing || !macos {127u8} else {1u8},
{
    if missing || !macos {127} else {1}
}

/// Select the tracked outputs this invocation may update.
pub fn source_updates(ci: bool, instructions: bool) -> (writes: (bool, bool))
    ensures writes.0 == !ci, writes.1 == (!ci && instructions),
{
    (!ci, !ci && instructions)
}

/// The empty development-branch answer renders the Copier default target, main.
pub fn inherited_target<'a>(answer: &'a str) -> (target: &'a str)
    ensures target@ == (if answer@.len() == 0 { "main"@ } else { answer@ }),
{
    if answer.is_empty() { "main" } else { answer }
}

pub struct AnswerFields {
    pub repository: bool,
    pub branch: bool,
}

pub open spec fn starts(bytes: Seq<u8>, key: Seq<u8>) -> bool {
    key.len() <= bytes.len() && forall|i: int| 0 <= i < key.len() ==> bytes[i] == key[i]
}

pub open spec fn ending(bytes: Seq<u8>) -> Seq<char> {
    if bytes.len() == 0 || bytes.last() != 10 { ""@ }
    else if bytes.len() >= 2 && bytes[bytes.len() - 2] == 13 { "\r\n"@ }
    else { "\n"@ }
}

fn line_ending(bytes: &[u8]) -> (suffix: &'static str)
    ensures suffix@ == ending(bytes@),
{
    let n = bytes.len();
    if n == 0 || bytes[n - 1] != 10 { "" }
    else if n >= 2 && bytes[n - 2] == 13 { "\r\n" }
    else { "\n" }
}

impl AnswerFields {
    pub fn complete(&self) -> (ok: bool)
        ensures ok == (self.repository && self.branch),
    { self.repository && self.branch }

    /// Return the two fragments emitted for this physical line, or reject a repeated key.
    pub fn line<'a>(&mut self, line: &'a str, repository: &'a str, branch: &'a str)
        -> (fragments: Option<(&'a str, &'a str)>)
        ensures ({
            let bytes = vstd::utf8::encode_utf8(line@);
            let repo = starts(bytes, vstd::utf8::encode_utf8("repository:"@));
            let dev = !repo && starts(bytes, vstd::utf8::encode_utf8("dev_branch:"@));
            let duplicate = (repo && old(self).repository) || (dev && old(self).branch);
            &&& fragments.is_none() == duplicate
            &&& final(self).repository == (old(self).repository || repo)
            &&& final(self).branch == (old(self).branch || dev)
            &&& match fragments {
                Some((text, suffix)) =>
                    text@ == (if repo { repository@ } else if dev { branch@ } else { line@ })
                    && suffix@ == (if repo || dev { ending(bytes) } else { ""@ }),
                None => true,
            }
        }),
    {
        let bytes = line.as_bytes();
        if byte_prefix(bytes, "repository:".as_bytes()) {
            if self.repository { return None; }
            self.repository = true;
            Some((repository, line_ending(bytes)))
        } else if byte_prefix(bytes, "dev_branch:".as_bytes()) {
            if self.branch { return None; }
            self.branch = true;
            Some((branch, line_ending(bytes)))
        } else { Some((line, "")) }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Map, Value};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs, io,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[cfg(not(verus_keep_ghost))]
fn repository(url: &str) -> Result<&str, String> {
    let invalid = || "origin must identify a GitHub owner/repository".to_owned();
    let (authority, path) = if let Some((_, rest)) = url.split_once("://") {
        let (authority, path) = rest.split_once('/').ok_or_else(invalid)?;
        let host = authority.rsplit('@').next().unwrap_or(authority);
        (host.split(':').next().unwrap_or(host), path)
    } else {
        let (authority, path) = url.split_once(':').ok_or_else(invalid)?;
        (authority.rsplit('@').next().unwrap_or(authority), path)
    };
    let path = path.trim_end_matches('/');
    let path = path.strip_suffix(".git").unwrap_or(path);
    let (owner, name) = path.split_once('/').ok_or_else(invalid)?;
    if !crate::verified_bindings::github_repository(
        authority.as_bytes(),
        owner.as_bytes(),
        name.as_bytes(),
    ) {
        return Err(invalid());
    }
    Ok(path)
}

#[cfg(not(verus_keep_ghost))]
fn event_branch(path: &Path, repo: &str) -> Result<Option<String>, String> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let event: Value = serde_json::from_slice(&bytes).map_err(|e| format!("GitHub event: {e}"))?;
    let identity = &event["repository"];
    Ok(identity["full_name"]
        .as_str()
        .filter(|s| s.eq_ignore_ascii_case(repo))
        .and_then(|_| identity["default_branch"].as_str())
        .filter(|s| !s.is_empty())
        .map(str::to_owned))
}

#[cfg(not(verus_keep_ghost))]
fn update_answers(text: &str, repo: &str, branch: &str) -> Result<String, String> {
    let repository = format!(
        "repository: {}",
        serde_json::to_string(repo).map_err(|e| e.to_string())?
    );
    let branch = format!(
        "dev_branch: {}",
        serde_json::to_string(branch).map_err(|e| e.to_string())?
    );
    let invalid = "expected exactly one repository and dev_branch in template-answers.yml";
    let mut fields = AnswerFields {
        repository: false,
        branch: false,
    };
    let mut result = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        let (text, suffix) = fields.line(line, &repository, &branch).ok_or(invalid)?;
        result.push_str(text);
        result.push_str(suffix);
    }
    if !fields.complete() {
        return Err(invalid.into());
    }
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
fn bind_repository_checks(settings: &mut Map<String, Value>, repo: &str) -> Result<(), String> {
    let Some(scoped) = settings.remove("additional_required_checks_by_repository") else {
        return Ok(());
    };
    let scoped: std::collections::BTreeMap<String, Vec<String>> =
        serde_json::from_value(scoped).map_err(|e| format!("pr-policy.json: {e}"))?;
    let base = settings
        .get_mut("required_checks")
        .and_then(Value::as_array_mut)
        .ok_or("pr-policy.json: expected a required_checks array")?;
    let mut repositories = std::collections::BTreeSet::new();
    for (name, checks) in scoped {
        let valid = name.split_once('/').is_some_and(|(owner, project)| {
            crate::verified_bindings::github_repository(
                b"github.com",
                owner.as_bytes(),
                project.as_bytes(),
            )
        });
        if !valid || !repositories.insert(name.to_ascii_lowercase()) {
            return Err(format!(
                "pr-policy.json: invalid or duplicate repository {name}"
            ));
        }
        for check in checks {
            if check.trim().is_empty() {
                return Err(format!("pr-policy.json: empty check for {name}"));
            }
            if name.eq_ignore_ascii_case(repo) && !base.iter().any(|existing| existing == &check) {
                base.push(Value::String(check));
            }
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn read_optional(path: &Path) -> Result<Option<Vec<u8>>, String> {
    match fs::read(path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct TemplateIdentity {
    repository: String,
    dev_branch: String,
}

#[cfg(not(verus_keep_ghost))]
fn add_workflow(
    policy: &Value,
    paths: &mut std::collections::BTreeSet<String>,
) -> Result<(), String> {
    if !policy.is_object() {
        return Err("host configuration must be an object".into());
    }
    if let Some(registries) = policy.get("registries") {
        let registries = registries.as_object().ok_or("invalid registries object")?;
        if let Some(path) = registries.get("workflow") {
            paths.insert(
                path.as_str()
                    .ok_or("invalid workflow registry path")?
                    .to_owned(),
            );
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn registered_workflows(root: &Path) -> Result<std::collections::BTreeSet<String>, String> {
    use std::collections::BTreeSet;
    let mut workflows = BTreeSet::new();
    let entry = crate::files::checked_path(root, ".chrono-harness/config.json")?;
    let Some(bytes) = read_optional(&entry)? else {
        return Ok(workflows);
    };
    let config: Value =
        serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", entry.display()))?;
    let Some(schema) = config["schema"]
        .as_str()
        .filter(|s| s.starts_with("chrono-git-configs/"))
    else {
        add_workflow(&config, &mut workflows)?;
        return Ok(workflows);
    };
    let platforms = config["platforms"]
        .as_object()
        .filter(|rows| !rows.is_empty())
        .ok_or("missing platform configurations")?;
    let mut configs = BTreeSet::new();
    for platform in platforms.values() {
        match schema {
            "chrono-git-configs/v1" => {
                configs.insert(platform.as_str().ok_or("missing platform policy path")?);
            }
            "chrono-git-configs/v2" | "chrono-git-configs/v3" => {
                let rows = platform["configurations"]
                    .as_array()
                    .filter(|rows| !rows.is_empty())
                    .ok_or("missing platform configurations")?;
                for row in rows {
                    configs.insert(row["path"].as_str().ok_or("missing platform policy path")?);
                }
            }
            _ => return Err(format!("unsupported Git config selector {schema}")),
        }
    }
    for registered in configs {
        let path = crate::files::checked_path(root, registered)?;
        let bytes = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let policy: Value =
            serde_json::from_slice(&bytes).map_err(|e| format!("{registered}: {e}"))?;
        if policy.get("platforms").is_some() {
            return Err(format!(
                "{registered}: expected a direct host configuration"
            ));
        }
        add_workflow(&policy, &mut workflows).map_err(|e| format!("{registered}: {e}"))?;
    }
    Ok(workflows)
}

#[cfg(not(verus_keep_ghost))]
struct FileChange {
    path: PathBuf,
    previous: Option<Vec<u8>>,
    next: Option<Vec<u8>>,
    mode: u32,
}

#[cfg(not(verus_keep_ghost))]
fn workflow_target<'a>(registered: &str, bytes: &'a [u8]) -> Result<(&'a str, String), String> {
    #[derive(serde::Deserialize)]
    struct Workflow<'a> {
        #[serde(borrow)]
        target_branch: &'a serde_json::value::RawValue,
    }
    let workflow: Workflow =
        serde_json::from_slice(bytes).map_err(|e| format!("{registered}: {e}"))?;
    let raw = workflow.target_branch.get();
    let branch =
        serde_json::from_str(raw).map_err(|e| format!("{registered}: target_branch: {e}"))?;
    Ok((raw, branch))
}

#[cfg(not(verus_keep_ghost))]
fn source_target(root: &Path) -> Result<String, String> {
    let mut target = None;
    for registered in registered_workflows(root)? {
        let path = crate::files::checked_path(root, &registered)?;
        let bytes = fs::read(path).map_err(|e| format!("{registered}: {e}"))?;
        let (_, branch) = workflow_target(&registered, &bytes)?;
        if branch.trim().is_empty() {
            return Err(format!("{registered}: missing template target branch"));
        }
        if let Some(previous) = &target {
            if previous != &branch {
                return Err(format!(
                    "{registered}: template target {branch:?} differs from {previous:?}"
                ));
            }
        } else {
            target = Some(branch);
        }
    }
    target.ok_or_else(|| "source template requires a registered workflow target".into())
}

#[cfg(not(verus_keep_ghost))]
fn workflow_changes(
    root: &Path,
    answers: &str,
    repo: &str,
    branch: &str,
) -> Result<Vec<FileChange>, String> {
    use std::os::unix::fs::PermissionsExt;
    let source: TemplateIdentity =
        serde_yaml_ng::from_str(answers).map_err(|e| format!("template-answers.yml: {e}"))?;
    let old_branch = inherited_target(&source.dev_branch);
    let mut changes = Vec::new();
    if source.repository.eq_ignore_ascii_case(repo) || old_branch == branch {
        return Ok(changes);
    }
    for registered in registered_workflows(root)? {
        let path = crate::files::checked_path(root, &registered)?;
        if path == root.join(".chrono-harness/pr.json")
            || path == root.join(".chrono-harness/template-answers.yml")
        {
            return Err(format!(
                "{registered}: workflow registry overlaps another setup output"
            ));
        }
        let bytes = fs::read(&path).map_err(|e| format!("{registered}: {e}"))?;
        let (raw, target) = workflow_target(&registered, &bytes)?;
        if target == old_branch {
            // RawValue borrows this exact top-level token from the input, preserving all other bytes.
            let start = raw.as_ptr().addr() - bytes.as_ptr().addr();
            let mut next = bytes.clone();
            next.splice(
                start..start + raw.len(),
                serde_json::to_vec(branch).map_err(|e| e.to_string())?,
            );
            let mode = fs::metadata(&path)
                .map_err(|e| format!("{registered}: {e}"))?
                .permissions()
                .mode();
            changes.push(FileChange {
                path,
                previous: Some(bytes),
                next: Some(next),
                mode,
            });
        }
    }
    Ok(changes)
}

#[cfg(not(verus_keep_ghost))]
fn apply_changes(changes: &[FileChange]) -> Result<(), String> {
    for (index, change) in changes.iter().enumerate() {
        if let Err(mut error) = write_changed(
            &change.path,
            change.previous.as_deref(),
            change.next.as_deref(),
            change.mode,
        ) {
            for done in changes[..index].iter().rev() {
                if let Err(rollback) = write_changed(
                    &done.path,
                    done.next.as_deref(),
                    done.previous.as_deref(),
                    done.mode,
                ) {
                    error.push_str(&format!("; restoring {}: {rollback}", done.path.display()));
                }
            }
            return Err(error);
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn write_changed(
    path: &Path,
    previous: Option<&[u8]>,
    next: Option<&[u8]>,
    mode: u32,
) -> Result<(), String> {
    if previous == next {
        return Ok(());
    }
    match next {
        Some(bytes) => crate::shared::replace(path, bytes, mode),
        None => fs::remove_file(path).map_err(|e| format!("{}: {e}", path.display())),
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn prepare(
    root: &Path,
    event: Option<&Path>,
    run: impl FnMut(&str, &[&str]) -> Result<String, String>,
) -> Result<String, String> {
    prepare_host(root, event, false, None, run)
}

#[cfg(not(verus_keep_ghost))]
pub fn prepare_host(
    root: &Path,
    event: Option<&Path>,
    ci: bool,
    template_repository: Option<&str>,
    mut run: impl FnMut(&str, &[&str]) -> Result<String, String>,
) -> Result<String, String> {
    let origin = run("git", &["config", "--get", "remote.origin.url"])?;
    let repo = repository(origin.trim())?;
    if let Some(name) = template_repository {
        let valid = name.split_once('/').is_some_and(|(owner, project)| {
            crate::verified_bindings::github_repository(
                b"github.com",
                owner.as_bytes(),
                project.as_bytes(),
            )
        });
        if !valid {
            return Err("expected --template-repository OWNER/REPO".into());
        }
    }
    let origin_branch =
        if template_repository.is_some_and(|source| source.eq_ignore_ascii_case(repo)) {
            None
        } else {
            Some(
                match event
                    .map(|path| event_branch(path, repo))
                    .transpose()?
                    .flatten()
                {
                    Some(branch) => branch,
                    None => run("git", &["ls-remote", "--symref", "origin", "HEAD"])?
                        .lines()
                        .filter_map(|line| line.split_once('\t'))
                        .find_map(|(target, name)| {
                            (name == "HEAD")
                                .then(|| target.strip_prefix("ref: refs/heads/"))
                                .flatten()
                        })
                        .filter(|s| !s.is_empty())
                        .ok_or("origin does not advertise its default branch")?
                        .to_owned(),
                },
            )
        };
    let tools: Map<String, Value> =
        serde_json::from_str(&run("mise", &["ls", "--current", "--json"])?)
            .map_err(|e| format!("mise selection: {e}"))?;
    let policy = root.join(".chrono-harness");
    // Serialize setup snapshots and replacements without leaving a lock file in the host.
    let directory = fs::File::open(&policy).map_err(|e| format!("{}: {e}", policy.display()))?;
    directory
        .lock()
        .map_err(|e| format!("{}: {e}", policy.display()))?;
    let branch = match origin_branch {
        Some(branch) => branch,
        None => source_target(root)?,
    };
    let answers = policy.join("template-answers.yml");
    let old_answers =
        fs::read_to_string(&answers).map_err(|e| format!("{}: {e}", answers.display()))?;
    let new_answers = update_answers(&old_answers, repo, &branch)?;
    let pr = policy.join("pr.json");
    let old_pr = read_optional(&pr)?;
    let new_pr = if tools.contains_key("http:chrono-pr") {
        let bytes =
            fs::read(policy.join("pr-policy.json")).map_err(|e| format!("pr-policy.json: {e}"))?;
        let mut settings: Map<String, Value> =
            serde_json::from_slice(&bytes).map_err(|e| format!("pr-policy.json: {e}"))?;
        bind_repository_checks(&mut settings, repo)?;
        settings.insert("repository".into(), repo.into());
        settings.insert("base".into(), branch.as_str().into());
        let mut output = serde_json::to_vec_pretty(&settings).map_err(|e| e.to_string())?;
        output.push(b'\n');
        Some(output)
    } else {
        None
    };
    let (update_answers_file, sync_rules) =
        source_updates(ci, tools.contains_key("http:chrono-instructions"));
    let pr_change = FileChange {
        path: pr,
        previous: old_pr,
        next: new_pr,
        mode: 0o600,
    };
    if !update_answers_file {
        apply_changes(&[pr_change])?;
        return Ok(format!("Configured {repo} on {branch}"));
    }
    let mut changes = workflow_changes(root, &old_answers, repo, &branch)?;
    if sync_rules {
        run(
            "mise",
            &[
                "exec",
                "--",
                "chrono-instructions",
                "sync-rules",
                "--host-root",
                ".",
            ],
        )?;
    }
    changes.push(pr_change);
    // The answers identify a completed binding. Apply them last so interrupted writes can be retried.
    changes.push(FileChange {
        path: answers,
        previous: Some(old_answers.into_bytes()),
        next: Some(new_answers.into_bytes()),
        mode: 0o600,
    });
    apply_changes(&changes)?;
    Ok(format!("Configured {repo} on {branch}"))
}

#[cfg(not(verus_keep_ghost))]
pub fn run(template_repository: Option<&str>) -> Result<String, String> {
    let ci = std::env::var("GITHUB_ACTIONS").as_deref() == Ok("true");
    let event = ci.then(|| std::env::var_os("GITHUB_EVENT_PATH")).flatten();
    prepare_host(
        Path::new("."),
        event.as_deref().map(Path::new),
        ci,
        template_repository,
        |program, args| {
            let output = Command::new(program)
                .args(args)
                .stderr(Stdio::inherit())
                .output()
                .map_err(|e| format!("{program}: {e}"))?;
            if !output.status.success() {
                return Err(format!(
                    "{program} {} exited {}",
                    args.join(" "),
                    output.status
                ));
            }
            String::from_utf8(output.stdout).map_err(|e| format!("{program}: {e}"))
        },
    )
}

/// Produce the finite POSIX dispatch table for a fresh checkout. The selector only
/// matches an observed key. Unknown keys fail before a download or link update.
#[cfg(not(verus_keep_ghost))]
pub fn ci_install_table(check_storage_and_links: bool) -> String {
    use crate::verified_bindings::{
        ci_link, ci_manager, ci_mise_asset, ci_mise_digest, ci_storage,
    };
    use std::fmt::Write;
    let mut table = String::from("ci_install_choice() {\n    case $1 in\n");
    let mut row = |key: String, action: &str| {
        writeln!(table, "        {key}) choice={action} ;;").expect("writing a String");
    };
    for available in [false, true] {
        for hosted in [false, true] {
            row(
                format!("manager-{}{}", u8::from(available), u8::from(hosted)),
                ci_manager(available, hosted),
            );
        }
    }
    for platform in ["Darwin/arm64", "Linux/x86_64"] {
        let asset = ci_mise_asset(platform).expect("registered platform");
        let digest = ci_mise_digest(asset).expect("registered asset");
        row(
            format!("platform-{platform}"),
            &format!("{asset}; digest={digest}"),
        );
    }
    if check_storage_and_links {
        for inside in [false, true] {
            row(format!("storage-{}", u8::from(inside)), ci_storage(inside));
        }
        for symlink in [false, true] {
            for same_target in [false, true] {
                row(
                    format!("link-{}{}", u8::from(symlink), u8::from(same_target)),
                    ci_link(symlink, same_target),
                );
            }
        }
    }
    table.push_str("        *) choice=unsupported ;;\n    esac\n}\n");
    table
}

/// Publish the links after the caller has selected its local or hosted manager.
/// Execute the same registered link operation with an existing mise or a
/// checksum-checked, short-lived manager from the hosted platform recipe.
#[cfg(not(verus_keep_ghost))]
pub fn ci_install_tools(tools: &[std::ffi::OsString]) -> Result<u8, String> {
    with_ci_manager(
        "bootstrap-mise.",
        None,
        |manager, _, hosted, cleanup_line| {
            link_tools_at(manager, tools, None, hosted, cleanup_line, None)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
fn entry_message(line: u32, message: &str) -> String {
    match std::env::var_os("CHRONO_PUBLIC_SH_ENTRY") {
        Some(path) if cfg!(target_os = "macos") => {
            format!("{}: line {line}: {message}", Path::new(&path).display())
        }
        Some(path) => format!("{}: {line}: {message}", Path::new(&path).display()),
        None => message.to_owned(),
    }
}

#[cfg(not(verus_keep_ghost))]
fn entry_output(command: &mut Command, line: u32) -> Result<std::process::Output, String> {
    use std::os::unix::process::ExitStatusExt;
    match command.output() {
        Ok(output) => Ok(output),
        Err(e)
            if std::env::var_os("CHRONO_PUBLIC_SH_ENTRY").is_some()
                && matches!(
                    e.kind(),
                    io::ErrorKind::NotFound | io::ErrorKind::PermissionDenied
                ) =>
        {
            let missing = e.kind() == io::ErrorKind::NotFound;
            let mac = cfg!(target_os = "macos");
            let mut program = PathBuf::from(command.get_program());
            if !missing && mac && program.components().count() == 1 {
                if let Some(path) = std::env::var_os("PATH").and_then(|p| {
                    std::env::split_paths(&p)
                        .map(|dir| dir.join(&program))
                        .find(|candidate| candidate.exists())
                }) {
                    program = path;
                }
            }
            let reason = if !missing {
                "Permission denied"
            } else if mac {
                "command not found"
            } else {
                "not found"
            };
            eprintln!(
                "{}",
                entry_message(line, &format!("{}: {reason}", program.display()))
            );
            let code = missing_command_status(missing, mac);
            Ok(std::process::Output {
                status: std::process::ExitStatus::from_raw(i32::from(code) << 8),
                stdout: Vec::new(),
                stderr: Vec::new(),
            })
        }
        Err(e) => Err(e.to_string()),
    }
}

#[cfg(not(verus_keep_ghost))]
fn entry_run(command: &mut Command, line: u32) -> Result<u8, String> {
    use std::os::unix::process::ExitStatusExt;
    let status = entry_output(
        command
            .stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit()),
        line,
    )?
    .status;
    Ok(crate::verified_bindings::native_policy::shell_exit(
        status.code(),
        status.signal(),
    ))
}

#[cfg(not(verus_keep_ghost))]
fn missing_parameter(line: u32, name: &str, required: Option<&str>) -> u8 {
    let mac = cfg!(target_os = "macos");
    let detail = required.unwrap_or(if mac {
        "unbound variable"
    } else {
        "parameter not set"
    });
    eprintln!("{}", entry_message(line, &format!("{name}: {detail}")));
    if mac { 1 } else { 2 }
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ComponentInstall {
    #[serde(default)]
    replace_existing_query: bool,
    stage_prefix: String,
    recipe: Option<PathBuf>,
    filter: Option<ComponentFilter>,
    system_binutils: Option<ComponentBinutils>,
    coreutils_line: Option<u32>,
    rustc_binding: Option<CompilerBinding>,
    #[serde(default)]
    generic_fixed_tools: Vec<String>,
    #[serde(default)]
    generic_fixed_error: bool,
    #[serde(default)]
    fixed_components_switch: bool,
    #[serde(default)]
    accept_tool_arguments: bool,
    tools: Vec<String>,
    lines: ComponentLines,
    fixed_lines: std::collections::BTreeMap<String, u32>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ComponentFilter {
    tools: Vec<String>,
    common_http_prefix: bool,
    awk_line: u32,
    awk_end_line: u32,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ComponentBinutils {
    version: String,
    source: String,
    platform_line: u32,
    query_line: u32,
    source_line: u32,
    update_line: u32,
    install_line: u32,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CompilerBinding {
    resolve_line: u32,
    link_line: u32,
}

#[cfg(not(verus_keep_ghost))]
fn path_has_program(name: &str) -> bool {
    let paths = std::env::var_os("PATH").unwrap_or_default();
    std::env::split_paths(&paths).any(|dir| {
        let path = dir.join(name);
        path.is_file() && rustix::fs::access(&path, rustix::fs::Access::EXEC_OK).is_ok()
    })
}

#[cfg(not(verus_keep_ghost))]
fn staged_command(name: &str, directory: Option<&Path>) -> Command {
    let mut command = Command::new(name);
    if let Some(directory) = directory {
        command.env("MISE_TRUSTED_CONFIG_PATHS", directory);
    }
    command
}

#[cfg(not(verus_keep_ghost))]
fn refresh_component_recipe(
    plan: &ComponentInstall,
    recipe: &Path,
    stage: &Path,
) -> Result<u8, String> {
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    use std::os::unix::process::ExitStatusExt;
    let mut expression =
        component_recipe_prefix(plan.filter.is_some(), plan.replace_existing_query)
            .as_bytes()
            .to_vec();
    expression.extend_from_slice(stage.file_name().unwrap_or_default().as_bytes());
    expression.extend_from_slice(br#""|"#);
    let file = fs::File::create(stage.join("mise.toml")).map_err(|e| e.to_string())?;
    let mut sed = Command::new("sed");
    sed.arg(std::ffi::OsString::from_vec(expression))
        .stdout(file)
        .stderr(Stdio::inherit());
    let out = if let Some(filter) = &plan.filter {
        let names = if filter.common_http_prefix {
            format!("http:({})", filter.tools.join("|"))
        } else {
            let ids: Vec<_> = filter
                .tools
                .iter()
                .map(|tool| format!("http:{tool}"))
                .collect();
            format!("({})", ids.join("|"))
        };
        let program = format!(
            "\n        /^\\[tools\\./ {{ selected = ($0 ~ /^\\[tools\\.\"{names}\"(\\]|\\.)/) }}\n        selected {{ print }}\n    "
        );
        let (reader, writer) = std::io::pipe().map_err(|e| e.to_string())?;
        // Both stages run concurrently. The original pipeline reports the last
        // stage's status, also when awk prints an error and closes its writer.
        std::thread::scope(|scope| {
            let awk = scope.spawn(move || {
                entry_output(
                    Command::new("awk")
                        .arg(program)
                        .arg(recipe)
                        .stdin(Stdio::inherit())
                        .stdout(writer)
                        .stderr(Stdio::inherit()),
                    filter_error_line(
                        cfg!(target_os = "macos"),
                        filter.awk_line,
                        filter.awk_end_line,
                    ),
                )
            });
            let result = entry_output(sed.stdin(reader), plan.lines.refresh);
            drop(sed);
            awk.join()
                .map_err(|_| "awk worker did not finish".to_string())??;
            result
        })?
    } else {
        entry_output(sed.arg(recipe).stdin(Stdio::inherit()), plan.lines.refresh)?
    };
    Ok(crate::verified_bindings::native_policy::shell_exit(
        out.status.code(),
        out.status.signal(),
    ))
}

#[cfg(not(verus_keep_ghost))]
fn prepare_component_binutils(
    plan: &ComponentBinutils,
    stage: &Path,
    line: &mut u32,
) -> Result<u8, String> {
    use std::io::Write;
    let command = |name| staged_command(name, Some(stage));
    let platform = entry_output(
        command("uname").arg("-s").stderr(Stdio::inherit()),
        plan.platform_line,
    )?;
    if &platform.stdout[..command_path_end(&platform.stdout)] != b"Linux" {
        return Ok(0);
    }
    let query = entry_output(
        command("dpkg-query")
            .args(["-W", "-f=${Version}", "binutils-x86-64-linux-gnu"])
            .stderr(Stdio::inherit()),
        plan.query_line,
    )?;
    if !crate::verified_bindings::hosted_setup::needs_package(
        plan.version.as_bytes(),
        &query.stdout[..command_path_end(&query.stdout)],
    ) {
        return Ok(0);
    }
    *line = plan.source_line;
    let list = stage.join("binutils.list");
    let mut file = fs::File::create(&list).map_err(|error| error.to_string())?;
    writeln!(file, "{}", plan.source).map_err(|error| error.to_string())?;
    drop(file);
    let mut source_list = std::ffi::OsString::from("Dir::Etc::sourcelist=");
    source_list.push(list);
    let apt = || {
        let mut cmd = command("sudo");
        cmd.args(["apt-get", "-o"]).arg(&source_list).args([
            "-o",
            "Dir::Etc::sourceparts=-",
            "-o",
            "APT::Get::List-Cleanup=false",
        ]);
        cmd
    };
    *line = plan.update_line;
    let status = entry_run(apt().arg("update"), *line)?;
    if status != 0 {
        return Ok(status);
    }
    *line = plan.install_line;
    entry_run(
        apt()
            .args([
                "install",
                "--yes",
                "--no-remove",
                "--no-install-recommends",
                "--allow-downgrades",
            ])
            .arg(format!("binutils={}", plan.version)),
        *line,
    )
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ComponentLines {
    stage: u32,
    refresh: u32,
    platform: u32,
    platform_error: u32,
    download: u32,
    checksum: u32,
    chmod: u32,
    bin: u32,
    tool_loop: u32,
    fixed_path: u32,
    case_path: Option<u32>,
    invalid_path: u32,
    install: u32,
    which: u32,
    link: u32,
    path: u32,
    done: u32,
}

#[cfg(not(verus_keep_ghost))]
pub fn ci_install_component(request: &Path, args: &[std::ffi::OsString]) -> Result<u8, String> {
    let bytes = fs::read(request).map_err(|error| error.to_string())?;
    let plan: ComponentInstall =
        serde_json::from_slice(&bytes).map_err(|error| error.to_string())?;
    if plan.stage_prefix.is_empty()
        || !plan
            .stage_prefix
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_' | b'.'))
    {
        return Err("invalid CI stage prefix".into());
    }
    if let Some(recipe) = &plan.recipe {
        if recipe.as_os_str().is_empty()
            || !recipe
                .components()
                .all(|part| matches!(part, std::path::Component::Normal(_)))
        {
            return Err("expected a checkout-relative CI recipe".into());
        }
    }
    if let Some(filter) = &plan.filter {
        if plan.recipe.is_none()
            || filter.tools.is_empty()
            || filter.tools.iter().any(|name| {
                name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
            })
        {
            return Err("expected a recipe with named CI tool sections".into());
        }
    }
    let tools: Vec<std::ffi::OsString> = plan.tools.iter().map(Into::into).collect();
    let requested = use_component_arguments(plan.accept_tool_arguments, args.len()).then_some(args);
    for declaration in &plan.tools {
        if let Some((name, _)) = declaration.split_once('=') {
            if !plan.fixed_lines.contains_key(name) {
                return Err(format!("missing CI diagnostic line for {name}"));
            }
        }
    }
    let cwd = std::env::var_os("PWD")
        .filter(|p| {
            Path::new(p).metadata().is_ok_and(|m| {
                use std::os::unix::fs::MetadataExt;
                Path::new(".")
                    .metadata()
                    .is_ok_and(|c| c.dev() == m.dev() && c.ino() == m.ino())
            })
        })
        .map(PathBuf::from)
        .unwrap_or(std::env::current_dir().map_err(|e| e.to_string())?);
    run_ci_manager(
        &plan.stage_prefix,
        None,
        Some(&plan),
        |manager, stage, hosted, cleanup_line| {
            let directory = if plan.recipe.is_some() {
                stage.unwrap_or(&cwd)
            } else {
                &cwd
            };
            if let Some(line) = plan.coreutils_line {
                let mac =
                    std::env::var_os("RUNNER_OS").as_deref() == Some(std::ffi::OsStr::new("macOS"));
                let unit = std::env::var_os("GITHUB_JOB").as_deref()
                    == Some(std::ffi::OsStr::new("unit_ci"));
                if mac && unit && needs_coreutils(true, mac, unit, path_has_program("gtimeout")) {
                    *cleanup_line = line;
                    let code = entry_run(
                        staged_command("brew", hosted.then_some(directory))
                            .args(["install", "coreutils"]),
                        line,
                    )?;
                    if code != 0 {
                        return Ok(code);
                    }
                }
            }
            link_tools_at(
                manager,
                &tools,
                requested,
                false,
                cleanup_line,
                Some((&plan, directory, hosted)),
            )
        },
    )
}

/// Resolve the manager and retain its temporary directory throughout the installation.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn with_ci_manager(
    stage_prefix: &str,
    data_directory: Option<&std::ffi::OsStr>,
    install: impl FnOnce(&std::ffi::OsStr, Option<&Path>, bool, &mut u32) -> Result<u8, String>,
) -> Result<u8, String> {
    run_ci_manager(stage_prefix, data_directory, None, install)
}

#[cfg(not(verus_keep_ghost))]
fn run_ci_manager(
    stage_prefix: &str,
    data_directory: Option<&std::ffi::OsStr>,
    component: Option<&ComponentInstall>,
    install: impl FnOnce(&std::ffi::OsStr, Option<&Path>, bool, &mut u32) -> Result<u8, String>,
) -> Result<u8, String> {
    use crate::verified_bindings::{ci_manager, ci_mise_asset, ci_mise_digest};
    use std::ffi::OsStr;
    use std::io::Write;
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::process::ExitStatusExt;

    let hosted = std::env::var_os("GITHUB_ACTIONS").as_deref() == Some(OsStr::new("true"));
    let available = path_has_program("mise");
    // The macOS shell attributes an EXIT trap to the active compound command.
    let mut cleanup_line = 20;
    let manager_mode = ci_manager(available, hosted);
    let recipe = component.and_then(|plan| plan.recipe.as_deref());
    let staged_recipe = stage_component_recipe(recipe.is_some(), hosted);
    if manager_mode == "unavailable" {
        return Err("Install mise and run mise trust in the checkout".into());
    }
    if manager_mode == "existing" && !staged_recipe {
        return install(OsStr::new("mise"), None, hosted, &mut cleanup_line);
    }
    let configured = |tool: &str| {
        let mut cmd = Command::new(tool);
        if let Some(directory) = data_directory {
            cmd.env("MISE_DATA_DIR", directory);
        }
        cmd
    };
    let platform_asset = |trusted: Option<&Path>| -> Result<(&str, &str), String> {
        let uname = |option| -> Result<String, String> {
            let mut command = configured("uname");
            if let Some(directory) = trusted {
                command.env("MISE_TRUSTED_CONFIG_PATHS", directory);
            }
            let out = entry_output(
                command.arg(option).stderr(Stdio::inherit()),
                component.map_or(25, |p| p.lines.platform),
            )?;
            let end = command_path_end(&out.stdout);
            Ok(String::from_utf8_lossy(&out.stdout[..end]).into_owned())
        };
        let platform = format!("{}/{}", uname("-s")?, uname("-m")?);
        let asset = ci_mise_asset(&platform).ok_or("Unsupported runner platform")?;
        Ok((
            asset,
            ci_mise_digest(asset).ok_or("Unsupported runner platform")?,
        ))
    };
    let early_asset = if staged_recipe {
        None
    } else {
        Some(platform_asset(None)?)
    };
    let stage_line = component.map_or(28, |p| p.lines.stage);
    let public_entry =
        data_directory.is_none() && std::env::var_os("CHRONO_PUBLIC_SH_ENTRY").is_some();
    let Some(temp) = std::env::var_os("RUNNER_TEMP") else {
        if public_entry {
            return Ok(missing_parameter(stage_line, "RUNNER_TEMP", None));
        }
        return Err("RUNNER_TEMP: parameter not set".into());
    };
    let native_stage;
    let stage = if public_entry || staged_recipe {
        use std::os::unix::ffi::OsStringExt;
        let parent = PathBuf::from(temp);
        let out = entry_output(
            Command::new("mktemp")
                .arg("-d")
                .arg(parent.join(format!("{stage_prefix}XXXXXXXX")))
                .stderr(Stdio::inherit()),
            stage_line,
        )?;
        if !out.status.success() {
            return Ok(crate::verified_bindings::native_policy::shell_exit(
                out.status.code(),
                out.status.signal(),
            ));
        }
        let mut bytes = out.stdout;
        bytes.truncate(command_path_end(&bytes));
        let path = PathBuf::from(std::ffi::OsString::from_vec(bytes));
        if path.parent() != Some(parent.as_path())
            || !path
                .file_name()
                .is_some_and(|n| n.as_encoded_bytes().starts_with(stage_prefix.as_bytes()))
            || !path.symlink_metadata().is_ok_and(|m| m.is_dir())
        {
            return Err("mktemp did not return the requested directory".into());
        }
        path
    } else {
        native_stage = tempfile::Builder::new()
            .prefix(stage_prefix)
            .rand_bytes(8)
            .tempdir_in(temp)
            .map_err(|e| e.to_string())?;
        native_stage.path().to_owned()
    };
    let mut exported: Option<PathBuf> = None;
    let install = || -> Result<u8, String> {
        if let (Some(plan), Some(recipe)) = (component, recipe) {
            cleanup_line = plan.lines.refresh;
            let code = refresh_component_recipe(plan, recipe, &stage)?;
            if code != 0 {
                return Ok(code);
            }
            exported = Some(stage.clone());
            if let Some(binutils) = &plan.system_binutils {
                let code = prepare_component_binutils(binutils, &stage, &mut cleanup_line)?;
                if code != 0 {
                    return Ok(code);
                }
            }
            if manager_mode == "existing" {
                return install(OsStr::new("mise"), Some(&stage), hosted, &mut cleanup_line);
            }
            cleanup_line = plan.lines.platform_error;
        }
        let configured = |name: &str| {
            let mut command = configured(name);
            if let Some(directory) = &exported {
                command.env("MISE_TRUSTED_CONFIG_PATHS", directory);
            }
            command
        };
        let (asset, digest) = match early_asset {
            Some(selected) => selected,
            None => platform_asset(Some(&stage))?,
        };
        let manager = stage.join("mise");
        let mut url = format!(
            "https://github.com/jdx/mise/releases/download/v2026.11.12/mise-v2026.11.12-{asset}"
        );
        if component.is_some_and(|p| p.filter.is_some()) {
            url.push_str("?request=");
            url.push_str(&stage.file_name().unwrap_or_default().to_string_lossy());
        }
        let mut download = configured("curl");
        if data_directory.is_some() {
            download.args(["-fsSL", &url, "-o"]);
        } else {
            download.args([
                "--fail",
                "--silent",
                "--show-error",
                "--location",
                &url,
                "--output",
            ]);
        }
        let download_line = component.map_or(31, |p| p.lines.download);
        if component.is_some() {
            cleanup_line = download_line;
        }
        let code = entry_run(download.arg(&manager), download_line)?;
        if code != 0 {
            return Ok(code);
        }

        use std::io::Seek;
        let mut input = tempfile::tempfile().map_err(|e| e.to_string())?;
        writeln!(input, "{digest}  mise").map_err(|e| e.to_string())?;
        input.rewind().map_err(|e| e.to_string())?;
        let checksum_line = component.map_or(32, |p| p.lines.checksum);
        if component.is_some() {
            cleanup_line = checksum_line;
        }
        let checksum = entry_output(
            configured("shasum")
                .args(["-a", "256", "-c", "-"])
                .current_dir(&stage)
                .stdin(input)
                .stdout(Stdio::inherit())
                .stderr(Stdio::inherit()),
            checksum_line,
        )?
        .status;
        let code =
            crate::verified_bindings::native_policy::shell_exit(checksum.code(), checksum.signal());
        if code != 0 {
            return Ok(code);
        }
        if public_entry {
            let chmod_line = component.map_or(33, |p| p.lines.chmod);
            if component.is_some() {
                cleanup_line = chmod_line;
            }
            let code = entry_run(configured("chmod").arg("700").arg(&manager), chmod_line)?;
            if code != 0 {
                return Ok(code);
            }
        } else {
            fs::set_permissions(&manager, fs::Permissions::from_mode(0o700))
                .map_err(|e| e.to_string())?;
        }
        if component.is_some() && recipe.is_none() && hosted {
            exported = std::env::var_os("PWD").map(PathBuf::from);
        }
        install(manager.as_os_str(), Some(&stage), hosted, &mut cleanup_line)
    };
    let mut result = install();
    if public_entry || staged_recipe {
        if let Err(message) = &result {
            eprintln!("{message}");
            result = Ok(1);
        }
        let trap_line = if cfg!(target_os = "macos") {
            cleanup_line
        } else {
            1
        };
        let mut remove = Command::new("rm");
        if let Some(directory) = &exported {
            remove.env("MISE_TRUSTED_CONFIG_PATHS", directory);
        }
        let cleanup = entry_run(remove.args(["-rf", "--"]).arg(stage), trap_line)?;
        if cleanup != 0 {
            return Ok(cleanup);
        }
    }
    result
}

#[cfg(not(verus_keep_ghost))]
pub fn ci_link_tools(
    manager: &std::ffi::OsStr,
    tools: &[std::ffi::OsString],
    trust_checkout: bool,
) -> Result<u8, String> {
    link_tools_at(manager, tools, None, trust_checkout, &mut 0, None)
}

#[cfg(not(verus_keep_ghost))]
fn link_tools_at(
    manager: &std::ffi::OsStr,
    tools: &[std::ffi::OsString],
    requested: Option<&[std::ffi::OsString]>,
    trust_checkout: bool,
    cleanup_line: &mut u32,
    component: Option<(&ComponentInstall, &Path, bool)>,
) -> Result<u8, String> {
    use std::ffi::{OsStr, OsString};
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    use std::os::unix::process::ExitStatusExt;

    fn exit(status: std::process::ExitStatus) -> u8 {
        crate::verified_bindings::native_policy::shell_exit(status.code(), status.signal())
    }

    let hosted = std::env::var_os("GITHUB_ACTIONS").as_deref() == Some(OsStr::new("true"));
    let fixed = if component.is_some_and(|(plan, _, _)| plan.fixed_components_switch) {
        std::env::var_os("CHRONO_CI_FIXED_COMPONENTS").as_deref() == Some(OsStr::new("1"))
    } else {
        hosted
    };
    let path_file = std::env::var_os("GITHUB_PATH").filter(|path| !path.is_empty());
    let links = Path::new(".chrono-harness/bin");
    let lines = component.map(|(p, _, _)| &p.lines);
    let configured = |name: &OsStr| {
        let mut cmd = Command::new(name);
        if let Some((_, dir, true)) = component {
            cmd.env("MISE_TRUSTED_CONFIG_PATHS", dir);
        }
        cmd
    };
    *cleanup_line = lines.map_or(45, |l| l.bin);
    let status = entry_run(
        configured(OsStr::new("mkdir")).arg("-p").arg(links),
        *cleanup_line,
    )?;
    if status != 0 {
        return Ok(status);
    }

    for item in requested.unwrap_or(tools) {
        *cleanup_line = lines.map_or(46, |l| l.tool_loop);
        let declaration = if requested.is_some() {
            // The shell matches fixed Action outputs against the caller's exact name.
            tools
                .iter()
                .filter_map(|value| value.to_str())
                .find(|value| {
                    let name = value.split_once('=').map_or(*value, |(name, _)| name);
                    item == OsStr::new(name)
                })
        } else {
            Some(item.to_str().ok_or("invalid CI tool declaration")?)
        };
        let (name, variable) = match declaration {
            Some(declaration) => {
                let (name, variable) = declaration.split_once('=').unwrap_or((declaration, ""));
                if name.is_empty()
                    || name.starts_with('-')
                    || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
                    || !variable
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b == b'_')
                {
                    return Err(format!("invalid CI tool declaration: {declaration}"));
                }
                (name, variable)
            }
            None => ("", ""),
        };
        let tool = if requested.is_some() {
            item.as_os_str()
        } else {
            OsStr::new(name)
        };
        let executable = if use_component_output(fixed, !variable.is_empty()) {
            let Some(value) = std::env::var_os(variable).filter(|v| !v.is_empty()) else {
                let subject = if component.is_some_and(|(plan, _, _)| {
                    plan.generic_fixed_error
                        || plan.generic_fixed_tools.iter().any(|tool| tool == name)
                }) {
                    "executable"
                } else {
                    name
                };
                let detail = format!("missing fixed {subject} from the installation Action");
                if let Some((p, _, _)) = component {
                    *cleanup_line = p.fixed_lines[name];
                    let status = missing_parameter(*cleanup_line, variable, Some(&detail));
                    // The macOS shell uses its EXIT trap status for a failed
                    // parameter expansion after the component stage exists.
                    let has_trap = p.recipe.is_some() || manager != OsStr::new("mise");
                    return Ok(fixed_output_status(
                        cfg!(target_os = "macos"),
                        has_trap,
                        status,
                    ));
                }
                if std::env::var_os("CHRONO_PUBLIC_SH_ENTRY").is_some() {
                    let order = [
                        "chrono-ci",
                        "chrono-host-bootstrap",
                        "chrono-harness",
                        "chrono-worktree",
                        "chrono-diagnostics",
                        "chrono-judge-ci",
                        "chrono-judge-routes",
                        "chrono-judge-registration",
                        "chrono-judge-projects",
                        "chrono-judge-filemap",
                    ];
                    if let Some(index) = order.iter().position(|tool| *tool == name) {
                        *cleanup_line = 50 + index as u32;
                        return Ok(missing_parameter(*cleanup_line, variable, Some(&detail)));
                    }
                }
                return Err(format!("{variable}: {detail}"));
            };
            let Some(mut prefix) = std::env::var_os("RUNNER_TEMP") else {
                if std::env::var_os("CHRONO_PUBLIC_SH_ENTRY").is_some() {
                    *cleanup_line = lines.map_or(63, |l| l.case_path.unwrap_or(l.fixed_path));
                    return Ok(missing_parameter(*cleanup_line, "RUNNER_TEMP", None));
                }
                return Err("RUNNER_TEMP: parameter not set".into());
            };
            prefix.push("/chrono-component.");
            if !component_path(
                value.as_bytes(),
                prefix.as_bytes(),
                format!("/{name}").as_bytes(),
            ) {
                *cleanup_line = lines.map_or(65, |l| l.invalid_path);
                return Err(format!("Invalid verified executable path for {name}"));
            }
            if rustix::fs::access(Path::new(&value), rustix::fs::Access::EXEC_OK).is_err() {
                *cleanup_line = lines.map_or(63, |l| l.fixed_path);
                return Ok(1);
            }
            value
        } else {
            let manager_command = || -> Result<Command, String> {
                let mut command = configured(manager);
                if let Some((plan, directory, _)) = component {
                    if plan.recipe.is_some() {
                        command.arg("-C").arg(directory);
                    }
                }
                if trust_checkout {
                    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
                    command.env("MISE_TRUSTED_CONFIG_PATHS", cwd);
                }
                Ok(command)
            };
            let which = || -> Result<Command, String> {
                let mut command = manager_command()?;
                command.arg("which").arg(tool).stdout(Stdio::piped());
                Ok(command)
            };
            let mut found = which()?
                .stderr(Stdio::null())
                .output()
                .map_err(|e| e.to_string())?;
            if !found.status.success() {
                let mut package = OsString::from("http:");
                package.push(tool);
                let status = entry_run(
                    manager_command()?.arg("install").arg(package),
                    lines.map_or(68, |l| l.install),
                )?;
                if status != 0 {
                    return Ok(status);
                }
                found = entry_output(
                    which()?.stderr(Stdio::inherit()),
                    lines.map_or(69, |l| l.which),
                )?;
                if !found.status.success() {
                    return Ok(exit(found.status));
                }
            }
            found.stdout.truncate(command_path_end(&found.stdout));
            OsString::from_vec(found.stdout)
        };
        let mut destination = OsString::from(".chrono-harness/bin/");
        destination.push(tool);
        let status = entry_run(
            configured(OsStr::new("ln"))
                .arg("-sfn")
                .arg(&executable)
                .arg(destination),
            lines.map_or(71, |l| l.link),
        )?;
        if status != 0 {
            return Ok(status);
        }
        if let Some(path) = &path_file {
            let output = match fs::OpenOptions::new().create(true).append(true).open(path) {
                Ok(file) => file,
                Err(error) if std::env::var_os("CHRONO_PUBLIC_SH_ENTRY").is_some() => {
                    let path = Path::new(path).display();
                    let text = error.to_string();
                    let reason = text.split(" (os error ").next().unwrap_or(&text);
                    let (status, message) = if cfg!(target_os = "macos") {
                        (1, format!("{path}: {reason}"))
                    } else {
                        let reason = if error.kind() == io::ErrorKind::NotFound {
                            "Directory nonexistent"
                        } else {
                            reason
                        };
                        (2, format!("cannot create {path}: {reason}"))
                    };
                    eprintln!("{}", entry_message(lines.map_or(73, |l| l.path), &message));
                    return Ok(status);
                }
                Err(error) => return Err(error.to_string()),
            };
            let status = exit(
                entry_output(
                    configured(OsStr::new("dirname"))
                        .arg(executable)
                        .stdin(Stdio::inherit())
                        .stdout(output)
                        .stderr(Stdio::inherit()),
                    lines.map_or(73, |l| l.path),
                )?
                .status,
            );
            if status != 0 {
                return Ok(status);
            }
        }
    }
    // A missing fixed output can exit with status zero on macOS. Bind
    // the compiler only after the entire tool loop has completed.
    if let Some(binding) = component.and_then(|(plan, _, _)| plan.rustc_binding.as_ref()) {
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::process::ExitStatusExt;
        *cleanup_line = binding.resolve_line;
        let out = entry_output(
            configured(OsStr::new("rustup"))
                .env_remove("RUSTUP_TOOLCHAIN")
                .args(["which", "rustc"])
                .stderr(Stdio::inherit()),
            binding.resolve_line,
        )?;
        if !out.status.success() {
            return Ok(crate::verified_bindings::native_policy::shell_exit(
                out.status.code(),
                out.status.signal(),
            ));
        }
        *cleanup_line = binding.link_line;
        let path = std::ffi::OsStr::from_bytes(&out.stdout[..command_path_end(&out.stdout)]);
        let code = entry_run(
            configured(OsStr::new("ln"))
                .arg("-sfn")
                .arg(path)
                .arg(".chrono-harness/bin/rustc"),
            *cleanup_line,
        )?;
        if code != 0 {
            return Ok(code);
        }
    }
    *cleanup_line = lines.map_or(76, |l| l.done);
    Ok(0)
}
