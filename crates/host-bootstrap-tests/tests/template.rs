#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{expect, policy::template::source_updates};
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::template::{prepare, source_updates};
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn ci_uses_committed_sources_and_local_setup_honors_selection() {
    let ci_with_rules = source_updates(true, true);
    let ci_without_rules = source_updates(true, false);
    let local_with_rules = source_updates(false, true);
    let local_without_rules = source_updates(false, false);
    #[cfg(verus_keep_ghost)]
    {
        expect(!ci_with_rules.0 && !ci_with_rules.1);
        expect(!ci_without_rules.0 && !ci_without_rules.1);
        expect(local_with_rules.0 && local_with_rules.1);
        expect(local_without_rules.0 && !local_without_rules.1);
    }
    #[cfg(not(verus_keep_ghost))]
    {
        assert_eq!(ci_with_rules, (false, false));
        assert_eq!(ci_without_rules, (false, false));
        assert_eq!(local_with_rules, (true, true));
        assert_eq!(local_without_rules, (true, false));
    }
}
}
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path};

#[cfg(not(verus_keep_ghost))]
const ANSWERS: &str = "# comments survive\r\nrepository: ''\r\nlocal: 'keep: me'\ndev_branch: ''";

#[cfg(not(verus_keep_ghost))]
fn host() -> tempfile::TempDir {
    let temp = tempfile::tempdir().unwrap();
    let settings = temp.path().join(".chrono-harness");
    fs::create_dir(&settings).unwrap();
    fs::write(settings.join("template-answers.yml"), ANSWERS).unwrap();
    fs::write(
        settings.join("pr-policy.json"),
        "{\"required_checks\":[\"CI\"]}",
    )
    .unwrap();
    fs::write(settings.join("pr.json"), "previous PR settings").unwrap();
    temp
}

#[cfg(not(verus_keep_ghost))]
fn run(
    root: &Path,
    event: Option<&Path>,
    commands: &[(&[&str], Result<&str, &str>)],
) -> Result<String, String> {
    let mut calls = commands.iter();
    let result = prepare(root, event, |program, args| {
        let (expected, response) = calls.next().expect("unexpected invocation");
        assert_eq!(program, expected[0]);
        assert_eq!(args, &expected[1..]);
        response.map(str::to_owned).map_err(str::to_owned)
    });
    assert!(calls.next().is_none());
    result
}
#[cfg(not(verus_keep_ghost))]
const ORIGIN: &[&str] = &["git", "config", "--get", "remote.origin.url"];
#[cfg(not(verus_keep_ghost))]
const DEFAULT: &[&str] = &["git", "ls-remote", "--symref", "origin", "HEAD"];
#[cfg(not(verus_keep_ghost))]
const SELECTION: &[&str] = &["mise", "ls", "--current", "--json"];
#[cfg(not(verus_keep_ghost))]
const SYNC: &[&str] = &[
    "mise",
    "exec",
    "--",
    "chrono-instructions",
    "sync-rules",
    "--host-root",
    ".",
];

#[cfg(not(verus_keep_ghost))]
#[test]
fn event_for_origin_selects_pr_and_rules_and_preserves_other_answers() {
    let host = host();
    let root = host.path();
    let event = root.join("event.json");
    fs::write(
        &event,
        r#"{"repository":{"full_name":"owner/a","default_branch":"project/dev"}}"#,
    )
    .unwrap();
    run(
        root,
        Some(&event),
        &[
            (ORIGIN, Ok("https://github.com/Owner/A.git")),
            (
                SELECTION,
                Ok(r#"{"http:chrono-pr":[],"http:chrono-instructions":[]}"#),
            ),
            (SYNC, Ok("synced")),
        ],
    )
    .unwrap();
    let pr: Value =
        serde_json::from_slice(&fs::read(root.join(".chrono-harness/pr.json")).unwrap()).unwrap();
    assert_eq!(
        pr,
        json!({"base":"project/dev","repository":"Owner/A","required_checks":["CI"]})
    );
    assert_eq!(
        fs::read_to_string(root.join(".chrono-harness/template-answers.yml")).unwrap(),
        "# comments survive\r\nrepository: \"Owner/A\"\r\nlocal: 'keep: me'\ndev_branch: \"project/dev\""
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn tracked_policy_adds_checks_only_for_the_declared_origin() {
    let host = host();
    let root = host.path();
    let settings = root.join(".chrono-harness");
    let policy = settings.join("pr-policy.json");
    fs::write(&policy, r#"{"required_checks":["CI"],"additional_required_checks_by_repository":{"Owner/Template":["CI","Harness setup"]}}"#).unwrap();
    for (origin, expected) in [
        (
            "https://github.com/owner/template",
            json!(["CI", "Harness setup"]),
        ),
        ("https://github.com/owner/topic", json!(["CI"])),
        ("https://github.com/fork/template", json!(["CI"])),
    ] {
        run(
            root,
            None,
            &[
                (ORIGIN, Ok(origin)),
                (DEFAULT, Ok("ref: refs/heads/main\tHEAD")),
                (SELECTION, Ok(r#"{"http:chrono-pr":[]}"#)),
            ],
        )
        .unwrap();
        let pr: Value =
            serde_json::from_slice(&fs::read(settings.join("pr.json")).unwrap()).unwrap();
        assert_eq!(pr["required_checks"], expected);
        assert!(pr.get("additional_required_checks_by_repository").is_none());
    }
    let old = fs::read(settings.join("pr.json")).unwrap();
    for invalid in [
        r#"{"Owner/Template":[" " ]}"#,
        r#"{"Owner/Template":["a"],"owner/template":["b"]}"#,
        r#"{"owner/too/many":["a"]}"#,
        r#"{"owner/template":"a"}"#,
    ] {
        fs::write(&policy, format!(r#"{{"required_checks":["CI"],"additional_required_checks_by_repository":{invalid}}}"#)).unwrap();
        assert!(
            run(
                root,
                None,
                &[
                    (ORIGIN, Ok("https://github.com/owner/template")),
                    (DEFAULT, Ok("ref: refs/heads/main\tHEAD")),
                    (SELECTION, Ok(r#"{"http:chrono-pr":[]}"#))
                ]
            )
            .is_err()
        );
        assert_eq!(fs::read(settings.join("pr.json")).unwrap(), old);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn ci_prepares_pr_binding_without_updating_tracked_template_sources() {
    let host = host();
    let root = host.path();
    let instructions = root.join("CLAUDE.md");
    fs::write(&instructions, "committed rules").unwrap();
    chrono_host_bootstrap::template::prepare_host(root, None, true, |program, args| {
        match (program, args) {
            ("git", ["config", "--get", "remote.origin.url"]) => {
                Ok("https://github.com/Owner/A".into())
            }
            ("git", ["ls-remote", "--symref", "origin", "HEAD"]) => {
                Ok("ref: refs/heads/main\tHEAD".into())
            }
            ("mise", ["ls", "--current", "--json"]) => {
                Ok(r#"{"http:chrono-pr":[],"http:chrono-instructions":[]}"#.into())
            }
            _ => panic!("unexpected CI command: {program} {args:?}"),
        }
    })
    .unwrap();
    let pr: Value =
        serde_json::from_slice(&fs::read(root.join(".chrono-harness/pr.json")).unwrap()).unwrap();
    assert_eq!(
        pr,
        json!({"base":"main","repository":"Owner/A","required_checks":["CI"]})
    );
    assert_eq!(
        fs::read_to_string(&instructions).unwrap(),
        "committed rules"
    );
    assert_eq!(
        fs::read_to_string(root.join(".chrono-harness/template-answers.yml")).unwrap(),
        ANSWERS
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn foreign_event_uses_remote_head_and_disabling_products_clears_old_pr_settings() {
    let host = host();
    let root = host.path();
    let event = root.join("event.json");
    fs::write(
        &event,
        r#"{"repository":{"full_name":"elsewhere/wrong","default_branch":"wrong"}}"#,
    )
    .unwrap();
    for origin in [
        "git@github.com:Other/B.git",
        "ssh://git@ssh.github.com:443/Other/B.git/",
        "https://GitHub.COM/Other/B",
    ] {
        let result = run(
            root,
            Some(&event),
            &[
                (ORIGIN, Ok(origin)),
                (DEFAULT, Ok("ref: refs/heads/trunk\tHEAD\nabcdef\tHEAD\n")),
                (SELECTION, Ok("{}")),
            ],
        )
        .unwrap();
        assert_eq!(result, "Configured Other/B on trunk");
        assert!(!root.join(".chrono-harness/pr.json").exists());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn invalid_origin_default_and_sync_failure_preserve_preexisting_files() {
    let host = host();
    let root = host.path();
    for invalid in [
        "/tmp/local",
        "https://github.com.evil/owner/repo",
        "git@github.com:only-owner",
        "https://github.com/owner/repo/tree",
        "https://github.com/./repo",
        "https://github.com/owner/..",
    ] {
        assert!(run(root, None, &[(ORIGIN, Ok(invalid))]).is_err());
    }
    assert!(
        run(
            root,
            None,
            &[
                (ORIGIN, Ok("https://github.com/Owner/A")),
                (DEFAULT, Ok("abc\tHEAD"))
            ]
        )
        .is_err()
    );
    let git = [
        (ORIGIN, Ok("https://github.com/Owner/A")),
        (DEFAULT, Ok("ref: refs/heads/main\tHEAD")),
    ];
    let commands = [
        git.as_slice(),
        &[
            (SELECTION, Ok(r#"{"http:chrono-instructions":[]}"#)),
            (SYNC, Err("sync error")),
        ],
    ]
    .concat();
    assert_eq!(run(root, None, &commands).unwrap_err(), "sync error");
    assert_eq!(
        fs::read_to_string(root.join(".chrono-harness/template-answers.yml")).unwrap(),
        ANSWERS
    );
    let answers = root.join(".chrono-harness/template-answers.yml");
    fs::write(&answers, "repository: x\nrepository: y\ndev_branch: dev").unwrap();
    assert!(
        run(
            root,
            None,
            &[git.as_slice(), &[(SELECTION, Ok("{}"))]].concat()
        )
        .is_err()
    );
    assert_eq!(
        fs::read_to_string(&answers).unwrap(),
        "repository: x\nrepository: y\ndev_branch: dev"
    );
    assert_eq!(
        fs::read_to_string(root.join(".chrono-harness/pr.json")).unwrap(),
        "previous PR settings"
    );
}
