//! Deployment checks for the files selected by this host.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../crates/host-bootstrap-tests/tests/support/first_install.rs"]
mod original_installation_test;

mod roadmap_lock {
    use super::*;

    verus! {
    #[derive(Clone, Copy)]
    pub enum RoadmapAction { Checkout, GithubScript, HostRelease }

    pub fn roadmap_action(action: RoadmapAction, owner_id: u64, repo_id: u64) -> (accepted: bool)
        ensures accepted == match action {
            RoadmapAction::Checkout => owner_id == 44036562 && repo_id == 197814629,
            RoadmapAction::GithubScript => owner_id == 44036562 && repo_id == 205262760,
            RoadmapAction::HostRelease => owner_id == 359866493 && repo_id == 1467658410,
        },
    {
        match action {
            RoadmapAction::Checkout => owner_id == 44036562 && repo_id == 197814629,
            RoadmapAction::GithubScript => owner_id == 44036562 && repo_id == 205262760,
            RoadmapAction::HostRelease => owner_id == 359866493 && repo_id == 1467658410,
        }
    }
    }
}
use roadmap_lock::{RoadmapAction, roadmap_action};

verus! {
/// Schedule maintenance after installing the selected tools and rules.
pub fn setup_sequence(commands: &[String], instructions: bool) -> (accepted: bool)
    ensures accepted == (commands.len() == (if instructions { 3usize } else { 2usize })
        && commands@[0]@ == "sh .chrono-harness/install-tools.sh"@
        && (!instructions || commands@[1]@ == "mise exec -- chrono-instructions sync-rules --host-root ."@)
        && commands@[commands@.len() - 1]@ == "sh .chrono-harness/setup-maintenance.sh"@),
{
    if commands.len() != (if instructions { 3usize } else { 2usize }) { return false; }
    commands[0] == "sh .chrono-harness/install-tools.sh".to_string() && (!instructions
        || commands[1] == "mise exec -- chrono-instructions sync-rules --host-root .".to_string())
        && commands[commands.len() - 1] == "sh .chrono-harness/setup-maintenance.sh".to_string()
}

pub fn deployed_maintenance() -> (source: &'static str) {
    include_str!("../setup-maintenance.sh")
}

/// The native test decodes the worker and mise registrations and hashes the
/// same script exercised with command doubles by the linked scratch test.
pub fn linked_scratch_binding(directory: &String, program: &String, no_args: bool,
    bind: &String, digest: &String) -> (accepted: bool)
    ensures accepted == (directory@ == "target/native-checks"@
        && program@ == ".chrono-harness/maintain-linked.sh"@
        && no_args
        && bind@ == "sh .chrono-harness/maintain-linked.sh --bind"@
        && digest@ == "a3d6dbf340f7bb1504d211e3f3fc17a429e4bcf643192a8f811ee9167faeb2ec"@),
{
    *directory == "target/native-checks".to_string()
        && *program == ".chrono-harness/maintain-linked.sh".to_string()
        && no_args
        && *bind == "sh .chrono-harness/maintain-linked.sh --bind".to_string()
        && *digest == "a3d6dbf340f7bb1504d211e3f3fc17a429e4bcf643192a8f811ee9167faeb2ec".to_string()
}

pub fn linked_scratch_adapter() -> &'static str {
    include_str!("../maintain-linked.sh")
}

pub fn maintenance_digest_matches(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "9f9266980667e120b253d2a2c1328ea5d6344d5c654d3d071902adb49255141d"@),
{
    *digest == "9f9266980667e120b253d2a2c1328ea5d6344d5c654d3d071902adb49255141d".to_string()
}

pub fn mise_manifest() -> (s: &'static str) {
    include_str!("../../.config/mise/conf.d/chrono-harness.toml")
}

/// The template renders these same rows into both mise platform tables.
pub fn installed_asset(linux: bool) -> (fields: (&'static str, usize))
    ensures linux ==> fields.0@ == "linux-x86_64"@ && fields.1 == 1,
        !linux ==> fields.0@ == "macos-aarch64"@ && fields.1 == 2,
{
    if linux {
        ("linux-x86_64", 1)
    } else {
        ("macos-aarch64", 2)
    }
}

/// mise reports file/key presence and applies the selected Rust-regex expression.
#[derive(Clone, Copy)]
pub enum InstalledValue { Pin, Use, Reject }

pub fn installed_value(present: bool, matches: bool) -> (action: InstalledValue)
    ensures !present ==> action == InstalledValue::Pin,
        present && matches ==> action == InstalledValue::Use,
        present && !matches ==> action == InstalledValue::Reject,
{
    if !present { InstalledValue::Pin } else if matches { InstalledValue::Use }
    else { InstalledValue::Reject }
}

pub fn installed_pattern(is_version: bool) -> (pattern: &'static str)
    ensures is_version ==> pattern@ == "^[0-9]+[.][0-9]+[.][0-9]+(-[A-Za-z0-9-]+([.][A-Za-z0-9-]+)*)?$"@,
        !is_version ==> pattern@ == "^sha256:[a-f0-9]{64}$"@,
{
    if is_version { "^[0-9]+[.][0-9]+[.][0-9]+(-[A-Za-z0-9-]+([.][A-Za-z0-9-]+)*)?$" } else { "^sha256:[a-f0-9]{64}$" }
}

pub fn installed_config() -> (s: &'static str) {
    include_str!("../../.config/mise/conf.d/selected-chrono-harness.toml")
}

/// The native owner check compares the registered modules against compiler dep-info.
pub fn native_owner_check() -> (source: &'static str) {
    include_str!("../../check.sh")
}

pub fn native_recipe() -> (source: &'static str) {
    include_str!("native-check.json")
}

pub fn deployed_tool_installer() -> (source: &'static str) {
    concat!(include_str!("../install-tools.sh"), "\0", include_str!("../installer/request.json"))
}

/// The public shell and Python launchers each select and check two deployed seeds.
pub fn first_install_launchers() -> (&'static str, &'static str) {
    (include_str!("install.sh"), include_str!("test_install.py"))
}

pub fn installer_digest_matches(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "e5a469d1a5ae42488b26de34e1a5870ce13a10ad457ebcbd024bec2519d6707d"@),
{
    *digest == "e5a469d1a5ae42488b26de34e1a5870ce13a10ad457ebcbd024bec2519d6707d".to_string()
}

/// Both deployed files are inputs to this proof compilation and its native test.
pub fn deployed_roadmap() -> (&'static str, &'static str) {
    (include_str!("../../.github/roadmap.cjs"), include_str!("../../.github/workflows/issue-roadmap.yml"))
}

pub fn deployed_roadmap_lock() -> &'static str {
    include_str!("../../.github/workflows/actions.lock")
}

/// The native caller hashes the actual UTF-8 bytes embedded above.
pub fn roadmap_matches(script: &String, workflow: &String) -> (accepted: bool)
    ensures accepted == (script@ == "42758eb3b762093ec764d7c1b83e5c3d67122eee1379e4d9838839557ac6345b"@ && workflow@ == "930124866ddaf25638153698dc67978fa1f30ae2bd0eb45a8aba30fd402725b8"@),
{
    *script == "42758eb3b762093ec764d7c1b83e5c3d67122eee1379e4d9838839557ac6345b".to_string() && *workflow == "930124866ddaf25638153698dc67978fa1f30ae2bd0eb45a8aba30fd402725b8".to_string()
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use serde_yaml::Value;

    #[test]
    fn registration_reply_is_in_the_native_proof_collection() {
        assert!(super::native_owner_check().contains(" .chrono-harness/ci/native-check.json "));
        let plan: Value = serde_yaml::from_str(super::native_recipe()).unwrap();
        let roots = plan["managed"]["compiler"]["roots"].as_sequence().unwrap();
        for (operation, suffix) in [
            (
                "verify.bootstrap-bindings",
                "crates/host-bootstrap/src/registered_methods.rs",
            ),
            (
                "verify.bootstrap-bindings-tests",
                "crates/host-bootstrap-tests/tests/../../host-bootstrap/src/registered_methods.rs",
            ),
        ] {
            let root = roots
                .iter()
                .find(|root| root["operation"].as_str() == Some(operation))
                .unwrap();
            assert_eq!(
                root["sources"]
                    .as_sequence()
                    .unwrap()
                    .iter()
                    .filter(|name| name.as_str() == Some(suffix))
                    .count(),
                1
            );
        }
    }

    fn sha256(bytes: &[u8]) -> String {
        use sha2::{Digest, Sha256};
        Sha256::digest(bytes)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    #[test]
    fn worker_selects_the_exercised_linked_scratch_adapter() {
        let config: serde_json::Value =
            serde_json::from_str(include_str!("../worktree.json")).unwrap();
        let op = &config["linked_scratch_maintenance"];
        let directory = op["directory"].as_str().unwrap().to_owned();
        let program = op["program"].as_str().unwrap().to_owned();
        let no_args = op["args"].as_array().unwrap().is_empty();
        let manifest = mise_manifest().parse::<toml::Table>().unwrap();
        let bind = manifest["tasks"]["harness-bind-scratch"]["run"]
            .as_str()
            .unwrap()
            .to_owned();
        let digest = sha256(linked_scratch_adapter().as_bytes());
        let empty = String::new();
        for (root, target, args_empty, command, hash, expected) in [
            (&directory, &program, no_args, &bind, &digest, true),
            (&program, &program, no_args, &bind, &digest, false),
            (&directory, &directory, no_args, &bind, &digest, false),
            (&directory, &program, false, &bind, &digest, false),
            (&directory, &program, no_args, &program, &digest, false),
            (&directory, &program, no_args, &bind, &empty, false),
        ] {
            assert_eq!(
                linked_scratch_binding(root, target, args_empty, command, hash),
                expected
            );
        }
    }

    #[test]
    fn first_install_launchers_bind_the_shipped_seeds() {
        use std::path::Path;

        let seeds = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../.chrono-harness/ci/seeds");
        let (shell, python) = first_install_launchers();
        for (system, machine, suffix) in [
            ("Darwin", "arm64", "macos-aarch64"),
            ("Linux", "x86_64", "linux-x86_64"),
        ] {
            let digest = |name: &str| {
                let bytes = std::fs::read(seeds.join(name)).unwrap();
                sha256(&bytes)
            };
            let installer = format!("chrono-host-bootstrap-{suffix}");
            let shell_row = format!(
                "'{system} {machine}') asset={installer}; expected={} ;;",
                digest(&installer)
            );
            assert!(
                shell.lines().any(|line| line.trim() == shell_row),
                "{installer}"
            );

            let driver = format!("chrono-test-first-install-{suffix}");
            let python_row = format!(
                r#"("{system}", "{machine}"): ("{suffix}", '{}'),"#,
                digest(&driver)
            );
            assert!(
                python.lines().any(|line| line.trim() == python_row),
                "{driver}"
            );
        }
    }

    #[test]
    fn deployed_tool_installer_matches_the_selected_template() {
        let timer = sha256(deployed_maintenance().as_bytes());
        assert!(maintenance_digest_matches(&timer));
        let digest = sha256(deployed_tool_installer().as_bytes());
        assert!(
            installer_digest_matches(&digest),
            "the launcher or its request differs from the selected host installation"
        );
    }

    fn when_selected(condition: &str, installed: &str, pinned: &str) -> String {
        format!("{{% if {condition} %}}{installed}{{% else %}}{pinned}{{% endif %}}")
    }

    // Reconstruct the actions of the host's actual mise expressions for every
    // outcome of its built-in file, TOML lookup and regex operations.
    fn installed_field_expression(is_version: bool, command: &str, index: usize) -> String {
        let (value, lookup, field) = if is_version {
            ("version", format!(r#"data["{command}"][0]"#), "version")
        } else {
            (
                "hash",
                format!(r#"read_toml(path=vars.chrono_selection)["{command}"][{index}]"#),
                "checksum",
            )
        };
        let action = |present, matches| match installed_value(present, matches) {
            InstalledValue::Pin if is_version => String::new(),
            InstalledValue::Pin => r#"{{ PLATFORM["checksum"] }}"#.to_owned(),
            InstalledValue::Use => format!("{{{{ {value} }}}}"),
            InstalledValue::Reject => {
                format!(r#"{{{{ throw(message="Invalid installed release {field}") }}}}"#)
            }
        };
        let assign = format!("{{% set {value} = {lookup} %}}");
        let pattern = installed_pattern(is_version);
        let check = format!(r#"{{% if {value} is matching(pat="{pattern}") %}}"#);
        let yes = action(true, true);
        let no = action(true, false);
        let fallback = action(false, false);
        let end = "{% endif %}";
        let otherwise = "{% else %}";
        let inner = format!("{assign}{check}{yes}{otherwise}{no}{end}");
        if is_version {
            let file = "{% if vars.chrono_selection is exists %}{% set data = read_toml(path=vars.chrono_selection) %}{% endif %}";
            let has = format!(r#"{{% if data is defined and "{command}" in data %}}"#);
            format!("{file}{has}{inner}{end}{fallback}")
        } else {
            when_selected("SELECTED", &inner, &fallback)
        }
    }

    #[test]
    fn installed_assets_use_the_verified_platforms() {
        let document: toml::Value = toml::from_str(installed_config()).unwrap();
        assert_eq!(
            document["vars"]["chrono_selection"].as_str(),
            Some("{{ config_root }}/.chrono-harness/state/tool-selection/versions.toml")
        );
        assert_eq!(
            document["vars"]["chrono_pins"].as_str(),
            Some("{{ config_root }}/.config/mise/conf.d/chrono-harness.toml")
        );
        let entries = document["tools"].as_table().unwrap();
        assert_eq!(entries.len(), 21);
        for (key, tool) in entries {
            let command = key.strip_prefix("http:").unwrap();
            let repository = match command {
                "chrono-cache" => "chrono-harness/chrono-harness-cache",
                "chrono-ci" => "chrono-harness/chrono-harness-ci",
                "chrono-diagnostics" => "chrono-harness/chrono-harness-diagnostics",
                "chrono-distribution" => "chrono-harness/chrono-harness-distribution",
                "chrono-harness" => "chrono-harness/chrono-harness-runner",
                "chrono-host-bootstrap" => "chrono-harness/chrono-harness-host-bootstrap",
                "chrono-host-release" => "chrono-harness/chrono-harness-host-release",
                "chrono-inputs" => "chrono-harness/chrono-harness-inputs",
                "chrono-instructions" => "chrono-harness/chrono-harness-instructions",
                "chrono-judge-ci" => "chrono-harness/chrono-harness-judge-ci",
                "chrono-judge-cost" => "chrono-harness/chrono-harness-judge-cost",
                "chrono-judge-filemap" => "chrono-harness/chrono-harness-judge-filemap",
                "chrono-judge-mixed" => "chrono-harness/chrono-harness-judge-mixed",
                "chrono-judge-projects" => "chrono-harness/chrono-harness-judge-projects",
                "chrono-judge-registration" => "chrono-harness/chrono-harness-judge-registration",
                "chrono-judge-routes" => "chrono-harness/chrono-harness-judge-routes",
                "chrono-judge-workflow" => "chrono-harness/chrono-harness-judge-workflow",
                "chrono-pr" => "chrono-harness/chrono-harness-pr",
                "chrono-test-git" => "chrono-harness/chrono-harness-test-git",
                "chrono-test-git-profile" => "chrono-harness/chrono-harness-test-git",
                "chrono-worktree" => "chrono-harness/chrono-harness-worktree",
                _ => panic!("unexpected selected tool {command}"),
            };
            let variable = format!("selected_{}", command.replace('-', "_"));
            assert_eq!(
                document["vars"][&variable].as_str(),
                Some(installed_field_expression(true, command, 0).as_str())
            );
            let selected = format!("vars.{variable}");
            let value = format!("{{{{ {selected} }}}}");
            let pin_tool =
                format!(r#"read_toml(path=vars.chrono_pins)["tools"]["http:{command}"]"#);
            let pinned_version = format!(r#"{{{{ {pin_tool}["version"] }}}}"#);
            let version = when_selected(&selected, &value, &pinned_version);
            assert_eq!(tool["version"].as_str(), Some(version.as_str()));
            let platforms = tool["platforms"].as_table().unwrap();
            assert_eq!(platforms.len(), 2);
            for (name, linux) in [("linux-x64", true), ("macos-arm64", false)] {
                let (suffix, index) = installed_asset(linux);
                let pin = format!(r#"{pin_tool}["platforms"]["{name}"]"#);
                let asset = format!(
                    "https://github.com/{repository}/releases/download/v{value}/{command}-{suffix}"
                );
                let pinned_url = format!(r#"{{{{ {pin}["url"] }}}}"#);
                let url = when_selected(&selected, &asset, &pinned_url);
                let checksum = installed_field_expression(false, command, index)
                    .replace("SELECTED", &selected)
                    .replace("PLATFORM", &pin);
                assert_eq!(platforms[name]["url"].as_str(), Some(url.as_str()));
                assert_eq!(
                    platforms[name]["checksum"].as_str(),
                    Some(checksum.as_str())
                );
            }
        }
    }

    fn roadmap_digest(source: &str) -> String {
        use sha2::{Digest, Sha256};
        Sha256::digest(source.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    fn commit_oid(sha: &str) -> bool {
        sha.len() == 40
            && sha
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            && !sha.bytes().all(|b| b == b'0')
    }

    fn pinned_release_verifier(workflow: &str) -> Option<String> {
        let prefix = "        uses: chrono-harness/chrono-harness-host-release@";
        let mut used = None;
        let mut projected = String::with_capacity(workflow.len());
        for line in workflow.split_inclusive('\n') {
            let Some(reference) = line.strip_prefix(prefix) else {
                projected.push_str(line);
                continue;
            };
            let sha = reference.strip_suffix('\n')?;
            if !commit_oid(sha) || used.is_some_and(|other| other != sha) {
                return None;
            }
            used = Some(sha);
            projected.push_str(prefix);
            projected.push_str("PINNED\n");
        }
        used.map(|_| projected)
    }

    #[test]
    fn release_verifier_requires_one_pinned_revision() {
        let (_, workflow) = deployed_roadmap();
        let prefix = "        uses: chrono-harness/chrono-harness-host-release@";
        let original = workflow
            .lines()
            .find_map(|line| line.strip_prefix(prefix))
            .unwrap();
        let alternative = if original.starts_with('a') {
            "b".repeat(40)
        } else {
            "a".repeat(40)
        };
        let fixed = workflow.replace(original, &"c".repeat(40));
        let all = workflow.replace(original, &alternative);
        assert_eq!(
            pinned_release_verifier(&fixed),
            pinned_release_verifier(&all)
        );
        let one = fixed.replacen(&"c".repeat(40), &alternative, 1);
        assert!(pinned_release_verifier(&one).is_none());
        assert!(pinned_release_verifier(&workflow.replace(original, "stable")).is_none());
    }

    fn locked_roadmap_reference<'a>(
        lock: &'a Value,
        workflow: &'a [Value],
        action: RoadmapAction,
    ) -> Option<(&'a str, &'a str)> {
        let repository = match action {
            RoadmapAction::Checkout => "actions/checkout",
            RoadmapAction::GithubScript => "actions/github-script",
            RoadmapAction::HostRelease => "chrono-harness/chrono-harness-host-release",
        };
        let mut matched = None;
        for item in workflow {
            let name = item.as_str()?;
            let (source, reference) = name.split_once('@')?;
            if !source.eq_ignore_ascii_case(repository) {
                continue;
            }
            if source != repository || matched.is_some() {
                return None;
            }
            let entry = lock["dependencies"].get(name)?;
            let sha = entry["commit"].as_str()?.strip_prefix("sha1-")?;
            if reference.is_empty()
                || !reference
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b'/'))
                || (if commit_oid(reference) {
                    reference != sha
                } else {
                    entry["ref"].as_str() != Some(reference)
                })
                || entry
                    .get("hostname")
                    .is_some_and(|v| v.as_str() != Some("github.com"))
                || !commit_oid(sha)
                || !roadmap_action(
                    action,
                    entry["owner_id"].as_u64()?,
                    entry["repo_id"].as_u64()?,
                )
            {
                return None;
            }
            matched = Some((name, sha));
        }
        matched
    }

    fn roadmap_structure(workflow: &str, lock: &str) -> Option<String> {
        let lock: Value = serde_yaml::from_str(lock).ok()?;
        if lock["version"].as_str()? != "v0.0.3" {
            return None;
        }
        let mapping = lock["workflows"][".github/workflows/issue-roadmap.yml"].as_sequence()?;
        let (checkout, _) = locked_roadmap_reference(&lock, mapping, RoadmapAction::Checkout)?;
        let (github_script, _) =
            locked_roadmap_reference(&lock, mapping, RoadmapAction::GithubScript)?;
        let (release, sha) = locked_roadmap_reference(&lock, mapping, RoadmapAction::HostRelease)?;
        let mut projected = String::with_capacity(workflow.len());
        for line in workflow.split_inclusive('\n') {
            if let Some(value) = line.strip_prefix("      - uses: ") {
                let repository = match value.strip_suffix('\n')? {
                    v if v == checkout => "actions/checkout",
                    v if v == github_script => "actions/github-script",
                    _ => return None,
                };
                projected.push_str("      - uses: ");
                projected.push_str(repository);
                projected.push_str("@LOCKED\n");
            } else if let Some(value) = line.strip_prefix("        uses: ") {
                if value.strip_suffix('\n')? != release {
                    return None;
                }
                projected.push_str("        uses: chrono-harness/chrono-harness-host-release@");
                projected.push_str(sha);
                projected.push('\n');
            } else {
                projected.push_str(line);
            }
        }
        pinned_release_verifier(&projected)
    }

    #[test]
    fn locked_roadmap_rejects_changes_to_its_deployment_contract() {
        let (script, workflow) = deployed_roadmap();
        let script_hash = roadmap_digest(script);
        let lock = deployed_roadmap_lock();
        let accepted = |candidate: &str, lock: &str| {
            roadmap_structure(candidate, lock)
                .is_some_and(|structure| roadmap_matches(&script_hash, &roadmap_digest(&structure)))
        };
        for (expected, changed) in [
            ("actions/checkout@", "other/checkout@"),
            ("contents: read", "contents: write"),
            ("    steps:\n", "    steps:\n      - run: echo extra\n"),
            ("releaseIssue(github, context)", "other(github, context)"),
        ] {
            let edit = workflow.replacen(expected, changed, 1);
            assert_ne!(edit, workflow);
            assert!(!accepted(&edit, lock));
        }
        for expected in [
            ".github/workflows/issue-roadmap.yml",
            "197814629",
            "205262760",
            "1467658410",
        ] {
            let edit = lock.replace(expected, "absent");
            assert_ne!(edit, lock);
            assert!(!accepted(workflow, &edit));
        }
        assert!(!accepted(workflow, ""));
    }

    #[test]
    fn deployed_roadmap_matches_the_selected_template() {
        let (script, workflow) = deployed_roadmap();
        let script_hash = roadmap_digest(script);
        let structure = roadmap_structure(workflow, deployed_roadmap_lock())
            .expect("the roadmap action references must belong to their GitHub workflow lock");
        let workflow_hash = roadmap_digest(&structure);
        assert!(
            roadmap_matches(&script_hash, &workflow_hash),
            "roadmap.cjs or issue-roadmap.yml differs from the selected template"
        );
        assert!(!roadmap_matches(&String::new(), &workflow_hash));
        assert!(!roadmap_matches(&script_hash, &String::new()));
    }
    fn setup_matches(source: &str, instructions: bool) -> bool {
        let Ok(doc) = source.parse::<toml::Table>() else {
            return false;
        };
        let instruction_tool = doc
            .get("tools")
            .and_then(toml::Value::as_table)
            .is_some_and(|tools| tools.contains_key("http:chrono-instructions"));
        let Some(setup) = doc
            .get("tasks")
            .and_then(|tasks| tasks.get("harness-setup"))
            .and_then(toml::Value::as_table)
        else {
            return false;
        };
        if instruction_tool != instructions
            || setup.keys().any(|key| key != "run" && key != "description")
        {
            return false;
        }
        let commands: Vec<String> = match setup.get("run") {
            Some(toml::Value::String(one)) => vec![one.clone()],
            Some(toml::Value::Array(steps)) => {
                let Some(all) = steps
                    .iter()
                    .map(|value| value.as_str().map(str::to_owned))
                    .collect::<Option<Vec<_>>>()
                else {
                    return false;
                };
                all
            }
            _ => return false,
        };
        setup_sequence(&commands, instructions)
    }

    #[test]
    fn mise_installs_the_selected_tools_before_refreshing_instructions() {
        let original = mise_manifest();
        let selected = true;
        assert!(setup_matches(original, selected));
        assert!(!setup_matches(
            &original.replace(
                "sh .chrono-harness/install-tools.sh",
                "sh .chrono-harness/install-tools.sh --dry-run"
            ),
            selected
        ));
        assert!(!setup_matches(
            &original.replace(
                "[tasks.harness-setup]",
                "[tasks.harness-setup]\ndepends = ['other']"
            ),
            selected
        ));
        let install_only = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'sh .chrono-harness/setup-maintenance.sh']";
        assert!(setup_matches(install_only, false));
        assert!(!setup_matches(install_only, true));
        assert!(!setup_matches(
            &install_only.replace(", 'sh .chrono-harness/setup-maintenance.sh'", ""),
            false
        ));
        let reverse = "[tools.'http:chrono-instructions']\n[tasks.harness-setup]\nrun=['mise exec -- chrono-instructions sync-rules --host-root .','sh .chrono-harness/install-tools.sh']";
        assert!(!setup_matches(reverse, true));
        let extra = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'another-command']";
        assert!(!setup_matches(extra, false));
    }
}
