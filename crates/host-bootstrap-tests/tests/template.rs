#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{
    expect,
    policy::template::{inherited_target, source_updates},
};
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::template::{inherited_target, prepare, source_updates};
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn empty_and_explicit_branch_answers_select_the_template_target() {
    let default = inherited_target("");
    let explicit = inherited_target("release/next");
    #[cfg(verus_keep_ghost)]
    {
        proof { reveal_strlit(""); reveal_strlit("main"); reveal_strlit("release/next"); }
        assert(default@ == "main"@);
        assert(explicit@ == "release/next"@);
    }
    #[cfg(not(verus_keep_ghost))]
    {
        assert_eq!(default, "main");
        assert_eq!(explicit, "release/next");
    }
}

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
#[test]
fn managed_cache_preserves_split_targets_and_two_phase_proof_order() {
    use std::{fs, os::unix::fs::symlink, process::Command};
    let root = tempfile::tempdir().unwrap();
    let path = root.path().canonicalize().unwrap();
    let target = path.join("actual target");
    let log = path.join("calls");
    fs::create_dir_all(target.join("debug")).unwrap();
    symlink(&target, path.join("target")).unwrap();
    for name in ["cargo", "chrono-host-bootstrap", "mkdir", "ln", "readlink"] {
        symlink(
            env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
            path.join(name),
        )
        .unwrap();
    }
    let recipe = serde_json::json!({
        "product":"prod", "tests":"tests","sources":["src/one.rs"],
        "lines":{"install":5,"runner":8,"scratch_owner":27,"scratch":12,"format_product":35,
                 "format_tests":36,"build":38,"test":49,"select":71,"sources":73},
        "managed":{"type":"split","links":["first","second"],"owner":"owner","mkdir":31,"physical":32,
          "no_run":40,"readlink":43,"link":44,
          "compiler":{"run":58,"collect":65,"version":"v","revision":"r",
              "roots":[{"operation":"a","sources":["./src/a"]},{"operation":"b","sources":["../b","./src/a"]}]}}
    });
    fs::write(path.join("recipe"), recipe.to_string()).unwrap();
    let run = |args: &[&str], set_target: bool, stop: usize| {
        fs::write(&log, b"").unwrap();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"));
        cmd.current_dir(&path)
            .env_clear()
            .env("PATH", &path)
            .env("COMPONENT_CHECK_CALLS", &log)
            .env("COMPONENT_CHECK_STOP", stop.to_string())
            .env("CHRONO_NATIVE_SCRATCH", &path)
            .args(["component-check-v1", "./check.sh", "3", "recipe"])
            .args(args);
        if set_target {
            cmd.env("CARGO_TARGET_DIR", "target");
        }
        let result = cmd.output().unwrap();
        let rows = fs::read_to_string(&log)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
            .collect::<Vec<_>>();
        (result, rows)
    };
    let (error, rows) = run(&["build"], false, 0);
    assert_eq!(error.status.code(), Some(2));
    assert_eq!(
        error.stderr,
        b"split native checks need a caller-owned CARGO_TARGET_DIR and a single phase\n"
    );
    assert!(rows.is_empty());
    let (status, rows) = run(&["verify"], true, 0);
    assert!(status.status.success());
    assert_eq!(
        rows[0]["args"],
        serde_json::json!([
            "native-scratch",
            "run",
            "/bin/bash",
            "./check.sh",
            "--native-in-directory",
            "verify"
        ])
    );
    let (status, rows) = run(&["--native-in-directory", "build"], true, 0);
    assert!(status.status.success());
    assert_eq!(rows.len(), 9);
    assert_eq!(rows[0]["target"], "target");
    assert_eq!(rows[1]["target"], serde_json::json!(target));
    assert_eq!(rows[4]["args"][1], "--no-run");
    assert_eq!(
        rows[8]["args"],
        serde_json::json!(["-s", "owner", target.join("debug/second")])
    );
    let (status, rows) = run(&["--native-in-directory", "--native"], true, 0);
    assert!(status.status.success());
    assert_eq!(rows.len(), 12);
    assert_eq!(rows[9]["args"][4], "--");
    assert_eq!(rows[9]["args"][5], "--test-threads=2");
    assert_eq!(
        rows[9]["path"],
        format!("{}/debug:{}", target.display(), path.display())
    );
    let args = ["--native-in-directory", "verify"];
    let (status, rows) = run(&args, true, 0);
    assert!(status.status.success());
    assert_eq!(rows.len(), 9);
    assert_eq!(rows[5]["args"][0], "run-compiler-proof");
    assert_eq!(rows[6]["args"][2], "b");
    assert_eq!(rows[7]["args"][0], "collect-compiler-proof");
    assert_eq!(
        rows[8]["args"],
        serde_json::json!([
            "collect-compiler-proof",
            path,
            "b",
            "verus",
            "v",
            "r",
            "../b",
            "./src/a"
        ])
    );
    for stop in 1..=9 {
        let (status, rows) = run(&args, true, stop);
        assert_eq!(rows.len(), stop);
        assert_eq!(status.status.code(), Some(if stop <= 3 { 37 } else { 1 }));
    }
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_bootstrap_selects_this_build_before_running_or_collecting_proofs() {
    use std::{fs, os::unix::fs::symlink, process::Command};
    let root = tempfile::tempdir().unwrap();
    let path = root.path().canonicalize().unwrap();
    let log = path.join("calls");
    fs::create_dir_all(path.join(".chrono-harness/ci")).unwrap();
    fs::create_dir(path.join(".chrono-harness/bin")).unwrap();
    for tool in [
        "cargo",
        "chrono-harness",
        "candidate cli",
        "mise",
        ".chrono-harness/bin/chrono-harness",
    ] {
        symlink(
            env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
            path.join(tool),
        )
        .unwrap();
    }
    let recipe = serde_json::json!({
        "product":"prod", "tests":"tests","sources":["src/one.rs"],
        "lines":{"install":15,"runner":18,"scratch_owner":21,"scratch":27,"format_product":30,
                 "format_tests":33,"build":32,"test":34,"select":37,"sources":43},
        "managed":{"type":"bootstrap","binary":"chrono-host-bootstrap","select_bin":36,
          "compiler":{"run":46,"collect":51,"version":"v","revision":"r",
              "roots":[{"operation":"a","sources":["./src/a"]},{"operation":"b","sources":["../b","./src/a"]},
              {"operation":"c","sources":["./src/c"]}]}}
    });
    fs::write(path.join("recipe"), recipe.to_string()).unwrap();
    fs::write(
        path.join(".chrono-harness/ci/units.json"),
        r#"{"collection":{"bootstrap":["bootstrap","ci-install","two words"]}}"#,
    )
    .unwrap();
    let selected = path.join("candidate cli");
    let run = |mode: &str, stop: usize, receipt: &str| {
        fs::write(&log, b"").unwrap();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"));
        cmd.current_dir(&path)
            .env_clear()
            .env("PATH", &path)
            .env("COMPONENT_CHECK_CALLS", &log)
            .env("COMPONENT_CHECK_STOP", stop.to_string())
            .env("CHRONO_NATIVE_SCRATCH", &path)
            .env("SELECTED_FILE", &selected)
            .env("PROOF_REPORT", receipt)
            .env("CHRONO_CI_HOST_BOOTSTRAP_EXECUTABLE", &selected)
            .args(["component-check-v1", "./check.sh", "3", "recipe"]);
        match mode {
            "hosted" => {
                cmd.env("GITHUB_ACTIONS", "true");
            }
            "local" => (),
            _ => {
                cmd.arg("--native-in-directory");
            }
        }
        let output = cmd.output().unwrap();
        let rows = fs::read_to_string(&log)
            .unwrap()
            .lines()
            .map(|row| serde_json::from_str::<serde_json::Value>(row).unwrap())
            .collect::<Vec<_>>();
        (output, rows)
    };
    let report = r#"{"other":1,"verification-results": {"success":true,"verified":7,"errors":0}}"#;
    let (out, rows) = run("internal", 0, report);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(rows.len(), 13);
    assert_eq!(
        rows[1]["args"],
        serde_json::json!([
            "build",
            "--locked",
            "--bin",
            "chrono-host-bootstrap",
            "--message-format=json-render-diagnostics",
            "--manifest-path",
            "prod"
        ])
    );
    assert_eq!(
        rows[4]["args"],
        serde_json::json!(["compiler-output-v1", "select-cargo-bin", path.join("prod")])
    );
    assert_eq!(
        rows[5]["args"],
        serde_json::json!([
            "select-native-cargo-library",
            path.join("prod"),
            path.join("cargo.jsonl")
        ])
    );
    assert_eq!(
        rows[6]["args"],
        serde_json::json!([
            "check-compiler-sources",
            "native",
            "build/lib with spaces",
            "src/one.rs"
        ])
    );
    assert!(rows[5..].iter().all(|r| r["program"] == "candidate cli"));
    assert!(
        rows[7..10]
            .iter()
            .all(|r| r["args"][0] == "run-compiler-proof")
    );
    assert!(
        rows[10..]
            .iter()
            .all(|r| r["args"][0] == "collect-compiler-proof")
    );
    assert_eq!(
        out.stdout,
        b"{\"success\": true, \"verified\": 7, \"errors\": 0}\n".repeat(3)
    );
    for stop in 1..=13 {
        let (out, rows) = run("internal", stop, report);
        assert_eq!(rows.len(), stop);
        assert_eq!(out.status.code(), Some(if stop <= 10 { 37 } else { 1 }));
        if stop > 10 {
            let op = ["a", "b", "c"][stop - 11];
            assert_eq!(out.stderr, format!("E_VERUS_COVERAGE: {op}\n").as_bytes());
            assert_eq!(
                out.stdout.iter().filter(|b| **b == b'\n').count(),
                stop - 10
            );
        }
    }
    for bad in ["", "{", "{}"] {
        let (out, rows) = run("internal", 0, bad);
        assert_eq!(out.status.code(), Some(1));
        assert_eq!(rows.len(), 11);
        assert!(out.stderr.ends_with(b"E_VERUS_COVERAGE: a\n"));
        assert!(out.stdout.is_empty());
    }
    let (out, rows) = run("local", 0, "");
    assert!(out.status.success());
    assert_eq!(rows[0]["program"], "mise");
    assert_eq!(
        rows[0]["args"],
        serde_json::json!([
            "exec",
            "--",
            "chrono-host-bootstrap",
            "ci-install",
            "two words"
        ])
    );
    let (out, rows) = run("hosted", 0, "");
    assert!(out.status.success());
    assert_eq!(rows[0]["program"], "candidate cli");
    assert_eq!(
        rows[0]["args"],
        serde_json::json!(["ci-install", "two words"])
    );
    assert_eq!(rows[1]["args"], serde_json::json!(["check"]));
    let (out, rows) = run("hosted", 1, "");
    assert_eq!(out.status.code(), Some(37));
    assert_eq!(rows.len(), 1);
    fs::write(
        path.join(".chrono-harness/ci/units.json"),
        r#"{"collection":{"bootstrap":["only"]}}"#,
    )
    .unwrap();
    let (out, rows) = run("hosted", 0, "");
    assert_eq!(out.status.code(), Some(4));
    assert!(rows.is_empty());
    let mut no_roots = recipe.clone();
    no_roots["managed"]["compiler"]["roots"] = serde_json::json!([]);
    let mut mixed = recipe.clone();
    mixed["dependencies"] =
        serde_json::json!({"metadata_line":1,"format_each":false,"source_failure":"conflict"});
    for bad in [no_roots, mixed] {
        fs::write(path.join("recipe"), bad.to_string()).unwrap();
        let (out, rows) = run("internal", 0, report);
        assert_eq!(out.status.code(), Some(1));
        assert!(rows.is_empty());
    }
    fs::write(path.join("recipe"), recipe.to_string()).unwrap();
    fs::remove_file(&selected).unwrap();
    let (out, rows) = run("internal", 0, report);
    assert_eq!(out.status.code(), Some(127));
    assert_eq!(rows.len(), 5);
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_registration_rejects_empty_and_uncovered_inputs_before_build() {
    use std::{fs, os::unix::fs::symlink, process::Command};
    let root = tempfile::tempdir().unwrap();
    let path = root.path().canonicalize().unwrap();
    let decl = serde_json::json!({
        "product":"prod","tests":"tests","sources":["src/lib.rs"],
        "lines":{"install":5,"runner":8,"scratch_owner":11,"scratch":18,"format_product":22,"format_tests":23,"build":45,"test":55,"select":76,"sources":78},
        "consumers":{"required":["first"],"failure":"missing","grep_line":64,"color_after_manifest":true,"exports":{"TEST_BIN":"under-test"}},
        "managed":{"type":"closure","fixture":"fixture","fixture_fmt":21,
            "metadata":28,"closure":34,"target":"test:consumer","mkdir":51,"link_git":52,
            "link_cli":53,"test_cli":"test-program","source_failure":"source list mismatch"}
    });
    fs::write(path.join("recipe"), decl.to_string()).unwrap();
    fs::create_dir(path.join(".chrono-harness")).unwrap();
    fs::write(path.join(".chrono-harness/FILEMAP.json"),serde_json::json!({"files":[{"path":"one","edges":[{"kind":"link","to":"two"}]}],"project_edges":[{"from":"two","to":"test:consumer","kind":"test-execution"}]}).to_string()).unwrap();
    for tool in [
        "cargo",
        "chrono-judge-filemap",
        "chrono-host-bootstrap",
        "mkdir",
        "ln",
        "chrono-test-git",
        "tee",
        "grep",
    ] {
        symlink(
            env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
            path.join(tool),
        )
        .unwrap();
    }
    for (keys, target, code) in [
        (serde_json::Value::Null, "test:consumer", 5),
        (serde_json::json!({}), "test:consumer", 5),
        (serde_json::json!({"one":[]}), "test:other", 5),
        (serde_json::json!({"one":[],"two":[]}), "test:consumer", 5),
        (serde_json::json!({"one":[]}), "test:consumer", 0),
    ] {
        let log = path.join("calls");
        fs::write(&log, b"").unwrap();
        let reply = serde_json::json!({"closure":{"predecessors":keys,"traversed":[
           {"edge":{"kind":"test-execution","to":target},"seeds":["one"]}]}});
        let out = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"))
            .env_clear()
            .current_dir(&path)
            .env("PATH", &path)
            .env("CHRONO_NATIVE_SCRATCH", &path)
            .env("COMPONENT_CHECK_CALLS", &log)
            .env("TEE_RESULT", "0")
            .env("CARGO_RESULT", "0")
            .env(
                "CLOSURE_REPLY",
                if keys.is_null() {
                    String::new()
                } else {
                    reply.to_string()
                },
            )
            .args([
                "component-check-v1",
                "./check.sh",
                "3",
                "recipe",
                "--native-in-directory",
            ])
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(code),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let rows: Vec<serde_json::Value> = fs::read_to_string(&log)
            .unwrap()
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(rows[0]["args"][3], "fixture");
        assert_eq!(rows[3]["args"][0], "metadata");
        assert_eq!(rows[4]["program"], "chrono-judge-filemap");
        if code == 0 {
            assert_eq!(
                rows[8]["args"][1],
                serde_json::json!(path.join("cargo/debug/test-program"))
            );
            assert_eq!(
                rows[9]["test_bin"],
                serde_json::json!(path.join("cargo/debug/under-test"))
            );
            let cargo = rows.iter().find(|row| row["args"][0] == "test").unwrap();
            assert_eq!(cargo["args"][4], "--config");
            assert_eq!(
                cargo["args"][5],
                format!(
                    r#"target.'cfg(all())'.runner=["/usr/bin/env","PATH={}/test-bin"]"#,
                    path.display()
                )
            );
        } else {
            assert_eq!(rows.len(), 5);
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(if keys.is_null() {
                    "missing closure output"
                } else if keys.as_object().unwrap().is_empty() {
                    "Cargo reported no local manifests"
                } else {
                    "E_INPUT_UNDECLARED"
                })
            );
        }
    }
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn component_native_check_keeps_argv_output_and_first_failure() {
    use std::{fs, os::unix::fs::symlink, process::Command};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let bin = root.join("bin");
    let scratch = root.join("scratch");
    fs::create_dir(&scratch).unwrap();
    fs::create_dir(&bin).unwrap();
    for tool in ["cargo", "chrono-host-bootstrap"] {
        symlink(
            env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
            bin.join(tool),
        )
        .unwrap();
    }
    let recipe = serde_json::json!({
        "product": "crates/p/Cargo.toml", "tests": "crates/t/Cargo.toml",
        "sources": ["src/verified.rs", "src/p.rs"],
        "lines": {"install":5, "runner":8, "scratch_owner":11, "scratch":17,
            "format_product":20,"format_tests":21,"build":23,"test":24,"select":32,"sources":35}
    });
    fs::write(root.join("recipe.json"), recipe.to_string()).unwrap();
    let command = |args: &[&str]| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"));
        cmd.current_dir(root)
            .env_clear()
            .env("PATH", &bin)
            .env("COMPONENT_CHECK_CALLS", root.join("calls"))
            .arg("component-check-v1")
            .arg("./check.sh")
            .arg("3")
            .arg("recipe.json")
            .args(args);
        cmd
    };
    for args in [&["--unknown"][..], &["--native", "additional"]] {
        let result = command(args).output().unwrap();
        assert_eq!(result.status.code(), Some(2));
        assert_eq!(result.stderr, b"usage: ./check.sh [--native]\n");
        assert!(result.stdout.is_empty());
        assert!(!root.join("calls").exists());
    }
    let missing = command(&["--native-in-directory"]).output().unwrap();
    assert_eq!(missing.status.code(), Some(1));
    assert_eq!(
        missing.stderr,
        b"./check.sh: line 17: CHRONO_NATIVE_SCRATCH: missing native check directory\n"
    );
    let localized = |arg: &str| {
        Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"))
            .current_dir(root)
            .env_clear()
            .env("PATH", root.join("empty"))
            .env("CHRONO_NATIVE_SCRATCH", &scratch)
            .args([
                "component-check-v1",
                "./check %d.sh",
                "5",
                "--bash-messages",
                " ligne ",
                "%1$s: rang %2$d: ",
                "commande absente",
                "%s: introuvable",
                "recipe.json",
                arg,
            ])
            .output()
            .unwrap()
    };
    let external = localized("--native-in-directory");
    assert_eq!(external.status.code(), Some(127));
    assert_eq!(
        external.stderr,
        b"./check %d.sh: ligne 20: cargo: commande absente\n"
    );
    let exec = localized("--native");
    assert_eq!(exec.status.code(), Some(127));
    assert_eq!(
        exec.stderr,
        b"./check %d.sh: rang 11: exec: chrono-host-bootstrap: introuvable\n"
    );
    let lease = command(&["--native"]).output().unwrap();
    assert!(lease.status.success());
    let row: serde_json::Value =
        serde_json::from_slice(&fs::read(root.join("calls")).unwrap()).unwrap();
    assert_eq!(
        row["args"],
        serde_json::json!([
            "native-scratch",
            "run",
            "/bin/bash",
            "./check.sh",
            "--native-in-directory"
        ])
    );
    let expected = vec![
        vec!["fmt", "--check", "--manifest-path", "crates/p/Cargo.toml"],
        vec!["fmt", "--check", "--manifest-path", "crates/t/Cargo.toml"],
        vec![
            "build",
            "--locked",
            "--message-format=json-render-diagnostics",
            "--manifest-path",
            "crates/p/Cargo.toml",
        ],
        vec!["test", "--locked", "--manifest-path", "crates/t/Cargo.toml"],
        vec!["select-native-cargo-library"],
        vec![
            "check-compiler-sources",
            "native",
            "build/lib with spaces",
            "src/verified.rs",
            "src/p.rs",
        ],
    ];
    let mut separate = recipe.clone();
    separate["inner"] = json!({"path":".chrono-harness/native-check.sh",
        "missing":"expected the directory allocated by chrono-host-bootstrap",
        "physical_test_binary":["TEST_BIN","cli"]});
    fs::write(root.join("recipe.json"), separate.to_string()).unwrap();
    let rejected = command(&["--native-in-directory"]).output().unwrap();
    assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
    fs::write(root.join("calls"), "").unwrap();
    let result = command(&["--native"]).output().unwrap();
    assert!(result.status.success(), "{result:?}");
    let row: Value = serde_json::from_slice(&fs::read(root.join("calls")).unwrap()).unwrap();
    assert_eq!(
        row["args"],
        json!([
            "native-scratch",
            "run",
            "/bin/bash",
            ".chrono-harness/native-check.sh"
        ])
    );
    let inner = || {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"));
        cmd.current_dir(root)
            .env_clear()
            .env("PATH", &bin)
            .env("COMPONENT_CHECK_CALLS", root.join("calls"))
            .args([
                "component-check-inner-v1",
                ".chrono-harness/native-check.sh",
                "3",
                "recipe.json",
                "unused",
            ]);
        cmd
    };
    let missing = inner().output().unwrap();
    assert_eq!(missing.status.code(), Some(1));
    assert_eq!(missing.stderr, b".chrono-harness/native-check.sh: line 17: CHRONO_NATIVE_SCRATCH: expected the directory allocated by chrono-host-bootstrap\n");
    fs::write(root.join("calls"), "").unwrap();
    fs::create_dir_all(scratch.join("real target")).unwrap();
    symlink(scratch.join("real target"), scratch.join("target link")).unwrap();
    let result = inner()
        .env("CHRONO_NATIVE_SCRATCH", &scratch)
        .env("CARGO_TARGET_DIR", scratch.join("target link"))
        .output()
        .unwrap();
    assert!(result.status.success(), "{result:?}");
    let rows: Vec<Value> = fs::read_to_string(root.join("calls"))
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    assert_eq!(rows.len(), 6);
    assert_eq!(rows[1]["args"][0], "build");
    assert_eq!(rows[2]["args"][0], "fmt");
    assert_eq!(
        rows[3]["test_bin"],
        json!(
            scratch
                .canonicalize()
                .unwrap()
                .join("real target/debug/cli")
        )
    );
    assert!(rows[4]["test_bin"].is_null());
    fs::write(root.join("recipe.json"), recipe.to_string()).unwrap();
    for stop in 0..=6 {
        fs::remove_file(root.join("calls")).unwrap();
        let build = scratch.join("build.jsonl");
        if build.exists() {
            fs::remove_file(&build).unwrap();
        }
        let mut cmd = command(&["--native-in-directory"]);
        cmd.env("CHRONO_NATIVE_SCRATCH", &scratch)
            .env("COMPONENT_CHECK_STOP", stop.to_string());
        if stop == 6 {
            cmd.env("CARGO_TARGET_DIR", "override");
        }
        let result = cmd.output().unwrap();
        let expected_code = match stop {
            0 => 0,
            5 | 6 => 1,
            _ => 37,
        };
        assert_eq!(result.status.code(), Some(expected_code));
        let rows: Vec<serde_json::Value> = fs::read_to_string(root.join("calls"))
            .unwrap()
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect();
        assert_eq!(rows.len(), if stop == 0 { 6 } else { stop });
        for (i, row) in rows.iter().enumerate() {
            if i == 4 {
                assert_eq!(
                    row["args"],
                    serde_json::json!([
                        "select-native-cargo-library",
                        root.canonicalize().unwrap().join("crates/p/Cargo.toml"),
                        build
                    ])
                );
            } else {
                assert_eq!(row["args"], serde_json::json!(expected[i]));
            }
            assert_eq!(
                row["program"],
                if i < 4 {
                    "cargo"
                } else {
                    "chrono-host-bootstrap"
                }
            );
            assert_eq!(row["tmp"], serde_json::json!(scratch));
            assert_eq!(
                row["target"],
                if stop == 6 {
                    serde_json::json!("override")
                } else {
                    serde_json::json!(scratch.join("cargo"))
                }
            );
        }
        assert_eq!(build.is_file(), stop == 0 || stop >= 3);
        if build.is_file() {
            assert_eq!(fs::read(&build).unwrap(), b"cargo event\n");
        }
        let stderr: &[u8] = match stop {
            5 => b"E_VERUS_COVERAGE: native library was not identified\n",
            6 => b"E_VERUS_COVERAGE: native library differs from required sources\n",
            _ => b"",
        };
        assert_eq!(result.stderr, stderr);
    }
    for tool in ["tee", "grep"] {
        symlink(
            env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
            bin.join(tool),
        )
        .unwrap();
    }
    let target = scratch.join("target with space");
    fs::create_dir(&target).unwrap();
    let physical = root.canonicalize().unwrap();
    let local = |name: &str| {
        json!({"source":null,
        "manifest_path":physical.join(format!("crates/{name}/Cargo.toml"))})
    };
    let valid = json!({"packages":[local("p"),{"source":"registry+index"},
        {"source":"git+ssh://github.com/chrono-harness-x/project"},
        {"source":"git+https://github.com/ChronoAIProject/chrono-harness-old"}]});
    let both = json!({"packages":[local("p"),local("t")]});
    for split in [true, false] {
        let mut policy = if split {
            separate.clone()
        } else {
            recipe.clone()
        };
        policy["dependencies"] = json!({"metadata_line":8,"format_each":split,
            "source_failure": if split {"native library differs from required sources"}
                else {"distribution: native library differs from required sources"}});
        policy["consumers"] = json!({"required":["first","other"],"failure":"missing",
            "grep_line":31,"color_after_manifest":!split});
        fs::write(root.join("recipe.json"), policy.to_string()).unwrap();
        let run = |p: &Value, t: &Value, stop: usize| {
            fs::write(root.join("calls"), "").unwrap();
            let mut cmd = if split {
                inner()
            } else {
                command(&["--native-in-directory"])
            };
            let out = cmd
                .env("CHRONO_NATIVE_SCRATCH", &scratch)
                .env("PRODUCT_METADATA", p.to_string())
                .env("TEST_METADATA", t.to_string())
                .env("COMPONENT_CHECK_STOP", stop.to_string())
                .env("CARGO_NET_OFFLINE", "false")
                .env("TEE_RESULT", "0")
                .env("CARGO_RESULT", "0")
                .output()
                .unwrap();
            let calls: Vec<Value> = fs::read_to_string(root.join("calls"))
                .unwrap()
                .lines()
                .map(|row| serde_json::from_str(row).unwrap())
                .collect();
            (out, calls)
        };
        let (out, rows) = run(if split { &valid } else { &both }, &both, 0);
        assert!(out.status.success(), "{out:?}");
        let kinds: Vec<_> = rows
            .iter()
            .take(5)
            .map(|x| x["args"][0].as_str().unwrap())
            .collect();
        assert_eq!(
            kinds,
            if split {
                ["metadata", "fmt", "metadata", "fmt", "build"]
            } else {
                ["metadata", "metadata", "fmt", "fmt", "build"]
            }
        );
        for (i, row) in rows.iter().enumerate() {
            assert_eq!(
                row["offline"],
                if i < (if split { 4 } else { 2 }) {
                    "false"
                } else {
                    "true"
                }
            );
            if split {
                assert!(row["target"].is_null());
            } else {
                assert_eq!(row["target"], json!(scratch.join("cargo")));
            }
        }
        if split {
            assert_eq!(rows[4]["args"][4], json!(scratch.join("product")));
            let test = rows.iter().find(|r| r["args"][0] == "test").unwrap();
            assert_eq!(test["args"][5], json!(scratch.join("tests")));
            assert_eq!(
                rows[7]["args"],
                json!([
                    "run",
                    "--quiet",
                    "--locked",
                    "--manifest-path",
                    "crates/p/Cargo.toml",
                    "--target-dir",
                    scratch.join("product"),
                    "--example",
                    "required_consumers",
                    "--",
                    scratch.join("tests.log"),
                    "first",
                    "other"
                ])
            );
            let (out, rows) = run(&valid, &both, 8);
            assert_eq!((out.status.code(), rows.len()), (Some(37), 8));
            let (out, rows) = run(&both, &both, 0);
            assert_eq!((out.status.code(), rows.len()), (Some(1), 1));
            assert_eq!(
                out.stderr,
                b"unexpected dependency source in crates/p/Cargo.toml\n"
            );
        }
        for stop in 1..=5 {
            let (out, rows) = run(&valid, &both, stop);
            assert_eq!((out.status.code(), rows.len()), (Some(37), stop));
        }
        for bad in [
            local("x"),
            json!({"source":"sparse+url"}),
            json!({"source":"git+ssh://GitHub.COM:Chrono-Harness/project"}),
            json!({"source":"git+https://github.com/ChronoAIProject/chrono-harness.git"}),
            json!({"source":"git+ssh://github.com/chronoaiProject/chrono-harness"}),
        ] {
            let (out, rows) = run(&valid, &json!({"packages":[local("t"),bad]}), 0);
            assert_eq!(
                (out.status.code(), rows.len()),
                (Some(1), if split { 3 } else { 2 })
            );
            let expected = if split {
                "unexpected dependency source in crates/t/Cargo.toml\n"
            } else {
                "unexpected source in t dependencies\n"
            };
            assert_eq!(out.stderr, expected.as_bytes());
        }
    }
    for (cargo, tee, missing, expected) in [
        (17, 0, false, 17),
        (17, 23, false, 23),
        (0, 23, false, 23),
        (0, 0, true, 1),
        (0, 0, false, 0),
    ] {
        fs::remove_file(root.join("calls")).unwrap();
        let mut logged = recipe.clone();
        logged["consumers"] = json!({
            "required": ["first", if missing {"absent"} else {"other"}, "first"],
            "failure": "required evidence consumer did not execute",
            "grep_line": 31,
            "color_after_manifest": true,
            "exports": {"TEST_BIN":"tool","PROFILE_BIN":"profile"}
        });
        fs::write(root.join("recipe.json"), logged.to_string()).unwrap();
        let result = command(&["--native-in-directory"])
            .env("CHRONO_NATIVE_SCRATCH", &scratch)
            .env("CARGO_TARGET_DIR", &target)
            .env("CARGO_RESULT", cargo.to_string())
            .env("TEE_RESULT", tee.to_string())
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(expected), "{result:?}");
        assert_eq!(result.stdout, b"test first ... ok\ntest other ... ok\n");
        assert_eq!(fs::read(scratch.join("tests.log")).unwrap(), result.stdout);
        let rows: Vec<Value> = fs::read_to_string(root.join("calls"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(rows[1]["args"][0], "build");
        assert_eq!(rows[2]["args"][0], "fmt");
        let test = rows.iter().find(|row| row["args"][0] == "test").unwrap();
        assert_eq!(
            test["args"],
            json!([
                "test",
                "--locked",
                "--manifest-path",
                "crates/t/Cargo.toml",
                "--color",
                "never",
                "--",
                "--format",
                "pretty"
            ])
        );
        for row in &rows[3..] {
            assert_eq!(row["test_bin"], json!(target.join("debug/tool")));
            assert_eq!(row["profile"], json!(target.join("debug/profile")));
        }
        if missing {
            assert_eq!(
                result.stderr,
                b"E_VERUS_COVERAGE: required evidence consumer did not execute: absent\n"
            );
            assert_eq!(rows.len(), 7);
        } else {
            assert!(result.stderr.is_empty());
            assert_eq!(rows.len(), if expected == 0 { 10 } else { 5 });
        }
    }
    let alias = root.join("linked target");
    symlink(&target, &alias).unwrap();
    for physical in [true, false] {
        let mut logged = recipe.clone();
        logged["consumers"] = json!({
            "required":["first","other"], "grep_line":31, "color_after_manifest":false,
            "failure":"required snapshot consumer did not pass"
        });
        if physical {
            logged["consumers"]["physical_test_binary"] = json!(["TEST_BIN", "tool"]);
        }
        fs::write(root.join("recipe.json"), logged.to_string()).unwrap();
        fs::remove_file(root.join("calls")).unwrap();
        let result = command(&["--native-in-directory"])
            .env("CHRONO_NATIVE_SCRATCH", &scratch)
            .env("CARGO_TARGET_DIR", &alias)
            .env("CARGO_RESULT", "0")
            .env("TEE_RESULT", "0")
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        let rows: Vec<Value> = fs::read_to_string(root.join("calls"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(rows.len(), 9);
        for row in rows {
            if row["args"][0] == "test" {
                assert_eq!(
                    row["args"],
                    json!([
                        "test",
                        "--color",
                        "never",
                        "--locked",
                        "--manifest-path",
                        "crates/t/Cargo.toml",
                        "--",
                        "--format",
                        "pretty"
                    ])
                );
                if physical {
                    assert_eq!(
                        row["test_bin"],
                        json!(target.canonicalize().unwrap().join("debug/tool"))
                    );
                    continue;
                }
            }
            assert!(row["test_bin"].is_null());
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_test_preparation_preserves_build_path_and_checks_selected_binary() {
    use std::{os::unix::fs::symlink, process::Command};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    for tool in [
        "mkdir",
        "mktemp",
        "git",
        "rm",
        "cargo",
        "chrono-host-bootstrap",
        "chrono-harness",
        "ln",
        "jq",
    ] {
        symlink(
            env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
            root.join(tool),
        )
        .unwrap();
    }
    let mut recipe = json!({
        "product":"crates/p/Cargo.toml","tests":"crates/t/Cargo.toml","sources":["src/lib.rs"],
        "lines":{"install":5,"runner":8,"scratch_owner":15,"scratch":16,
            "format_product":20,"format_tests":23,"build":22,"test":29,"select":39,"sources":41},
        "temporary":{"root":".chrono-harness/native-check","cleanup_line":50}
    });
    let run = |recipe: &Value, file: &str, fail: &str| {
        fs::write(root.join("recipe.json"), recipe.to_string()).unwrap();
        fs::write(root.join("calls"), "").unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"))
            .current_dir(&root)
            .env_clear()
            .env("PATH", &root)
            .env("COMPONENT_CHECK_CALLS", root.join("calls"))
            .env("SCRATCH_FAILURE", fail)
            .env("CLEANUP_RESULT", "0")
            .env("SELECTED_FILE", root.join(file))
            .args([
                "component-check-v1",
                "./check.sh",
                "3",
                "recipe.json",
                "--native",
            ])
            .output()
            .unwrap();
        let rows: Vec<Value> = fs::read_to_string(root.join("calls"))
            .unwrap()
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect();
        assert_eq!(
            rows.last().unwrap()["program"] == "rm",
            output.status.success(),
            "{output:?}"
        );
        (output, rows)
    };
    recipe["temporary"]["select_binary"] =
        json!({"source":"crates/p/src/main.rs","variable":"TEST_BIN","line":29});
    for (file, fail, expected) in [
        (
            "cargo",
            "chrono-harness",
            "native release entry was not identified",
        ),
        ("recipe.json", "", "native release executable is missing"),
        ("absent", "", "native release executable is missing"),
    ] {
        let (output, rows) = run(&recipe, file, fail);
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(
            output.stderr,
            format!("E_VERUS_COVERAGE: {expected}\n").as_bytes()
        );
        assert_eq!(rows.len(), 6);
    }
    let (output, rows) = run(&recipe, "cargo", "");
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        rows[5]["args"],
        json!([
            "compiler-output-v1",
            "select-cargo-bin",
            root.join("crates/p/Cargo.toml"),
            root.join("crates/p/src/main.rs")
        ])
    );
    for (index, row) in rows.iter().enumerate() {
        if index == 6 {
            assert_eq!(row["test_bin"], json!(root.join("cargo")));
        } else {
            assert!(row["test_bin"].is_null());
        }
    }
    recipe["temporary"]
        .as_object_mut()
        .unwrap()
        .remove("select_binary");
    recipe["temporary"]["git_runner"] = json!({"mkdir":27,"link":28,"encode":29});
    let (output, rows) = run(&recipe, "", "");
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        output.stderr,
        b"chrono-test-git is required by filemap tests\n"
    );
    assert_eq!(rows.len(), 5);
    symlink(
        env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
        root.join("chrono-test-git"),
    )
    .unwrap();
    for (fail, status, count) in [("ln", 17, 7), ("jq", 17, 8), ("", 0, 12)] {
        let (output, rows) = run(&recipe, "", fail);
        assert_eq!(output.status.code(), Some(status), "{output:?}");
        assert_eq!(rows.len(), count);
        let scratch = std::path::Path::new(rows[2]["tmp"].as_str().unwrap());
        assert!(scratch.starts_with(root.join(".chrono-harness/native-check")));
        assert_eq!(scratch.exists(), status != 0);
        let bin = scratch.join("test-bin");
        assert_eq!(
            rows[6]["args"],
            json!(["-s", root.join("chrono-test-git"), bin.join("git")])
        );
        for (index, row) in rows.iter().enumerate() {
            assert_eq!(row["path"], json!(root));
            if index >= 5 {
                assert_eq!(row["git"], json!(root.join("chrono-test-git")));
            } else {
                assert!(row["git"].is_null());
            }
        }
        if status == 0 {
            let runner = json!([
                "/usr/bin/env",
                format!("PATH={}:{}", bin.display(), root.display())
            ]);
            assert_eq!(
                rows[8]["args"],
                json!([
                    "test",
                    "--locked",
                    "--manifest-path",
                    "crates/t/Cargo.toml",
                    "--config",
                    format!("target.'cfg(all())'.runner={runner}")
                ])
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_directory_is_cleaned_only_after_creation_and_cleanup_can_fail() {
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::{os::unix::fs::symlink, process::Command};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    for tool in [
        "mkdir",
        "mktemp",
        "rm",
        "git",
        "cargo",
        "chrono-host-bootstrap",
    ] {
        symlink(
            env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
            root.join(tool),
        )
        .unwrap();
    }
    let recipe = json!({
        "product":"crates/p/Cargo.toml","tests":"crates/t/Cargo.toml","sources":["src/lib.rs"],
        "lines":{"install":5,"runner":8,"scratch_owner":15,"scratch":16,
            "format_product":20,"format_tests":23,"build":22,"test":24,"select":32,"sources":35},
        "temporary":{"root":".chrono-harness/state/native-check","cleanup_line":1}
    });
    fs::write(root.join("recipe.json"), recipe.to_string()).unwrap();
    let run = |arg: &str, fail: &str, cleanup: u8| {
        Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"))
            .current_dir(&root)
            .env_clear()
            .env("PATH", &root)
            .env("COMPONENT_CHECK_CALLS", root.join("calls"))
            .env("SCRATCH_FAILURE", fail)
            .env("CLEANUP_RESULT", cleanup.to_string())
            .process_group(0)
            .args(["component-check-v1", "./check.sh", "3", "recipe.json", arg])
            .output()
            .unwrap()
    };
    let internal = run("--native-in-directory", "", 0);
    assert_eq!(internal.status.code(), Some(2), "{internal:?}");
    assert_eq!(internal.stderr, b"usage: ./check.sh [--native]\n");
    let business = root.join(".chrono-harness/state/native-check");
    for (fail, cleanup, status, expected) in [
        ("mkdir", 29, 17, 1),
        ("mktemp", 29, 17, 2),
        ("cargo", 0, 17, 3),
        ("cargo", 29, 17, 3),
        ("", 29, 29, 9),
        ("", 0, 0, 9),
    ] {
        fs::write(root.join("calls"), "").unwrap();
        let result = run("--native", fail, cleanup);
        assert_eq!(result.status.code(), Some(status), "{result:?}");
        let rows: Vec<Value> = fs::read_to_string(root.join("calls"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(rows.len(), expected);
        if expected <= 2 {
            continue;
        }
        let scratch = std::path::Path::new(rows[2]["tmp"].as_str().unwrap());
        assert_eq!(scratch.parent(), Some(business.as_path()));
        assert_eq!(scratch.exists(), status != 0);
        if status != 0 {
            assert!(scratch.join(".chrono-native-owner").is_file());
        }
        if expected == 9 {
            let last = rows.last().unwrap();
            assert_eq!(last["program"], "rm");
            assert_eq!(last["args"], json!(["-rf", "--", scratch]));
            assert_eq!(last["tmp"], json!(scratch));
            assert_eq!(rows[3]["args"][0], "build");
            assert_eq!(rows[4]["args"][0], "fmt");
        }
    }
    let preserved = fs::read_dir(&business)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect::<Vec<_>>();
    assert_eq!(preserved.len(), 3);
    let unknown = business.join("check-0000000000000000");
    fs::create_dir(&unknown).unwrap();
    fs::write(unknown.join("private"), b"unknown").unwrap();
    fs::File::open(&unknown)
        .unwrap()
        .set_modified(std::time::SystemTime::UNIX_EPOCH)
        .unwrap();
    let held = fs::File::open(&preserved[0]).unwrap();
    held.lock_shared().unwrap();
    for i in 0..512 {
        fs::write(preserved[0].join(i.to_string()), b"example").unwrap();
    }
    held.set_modified(std::time::SystemTime::UNIX_EPOCH)
        .unwrap();
    let outside = root.join("outside");
    fs::write(&outside, b"original").unwrap();
    symlink(&outside, preserved[1].join("link")).unwrap();
    fs::File::open(&preserved[1])
        .unwrap()
        .set_modified(std::time::SystemTime::UNIX_EPOCH)
        .unwrap();
    assert!(run("--native", "", 0).status.success());
    assert!(preserved[0].exists());
    assert!(preserved[1].exists());
    assert_eq!(fs::read(&outside).unwrap(), b"original");
    assert!(preserved[2].exists());
    drop(held);
    assert!(run("--native", "", 0).status.success());
    assert!(preserved[0].exists());
    for entry in fs::read_dir(&preserved[0]).unwrap() {
        let p = entry.unwrap().path();
        fs::File::open(p)
            .unwrap()
            .set_modified(std::time::SystemTime::UNIX_EPOCH)
            .unwrap();
    }
    assert!(run("--native", "", 0).status.success());
    assert!(!preserved[0].exists());
    assert_eq!(fs::read(unknown.join("private")).unwrap(), b"unknown");
    let moved = root.join("moved");
    fs::rename(&business, &moved).unwrap();
    symlink(&moved, &business).unwrap();
    assert_eq!(run("--native", "", 0).status.code(), Some(1));
    fs::remove_file(&business).unwrap();
    fs::rename(&moved, &business).unwrap();
    for (target, signal, exit, count, diagnostic) in [
        ("signal/term/parent", Some(15), None, 3, false),
        ("signal/term/group", Some(15), None, 3, true),
        ("signal/term/child", None, Some(143), 3, true),
        ("signal/int/parent", None, Some(0), 9, false),
        ("signal/int/group", Some(2), None, 3, false),
        ("signal/int/child", None, Some(130), 3, false),
    ] {
        fs::write(root.join("calls"), "").unwrap();
        let result = run("--native", target, 0);
        assert_eq!(result.status.signal(), signal, "{target}: {result:?}");
        assert_eq!(result.status.code(), exit, "{target}: {result:?}");
        let rows: Vec<Value> = fs::read_to_string(root.join("calls"))
            .unwrap()
            .lines()
            .map(|row| serde_json::from_str(row).unwrap())
            .collect();
        assert_eq!(rows.len(), count, "{target}: {rows:?}");
        assert_eq!(rows.last().unwrap()["program"] == "rm", exit == Some(0));
        assert_eq!(
            std::path::Path::new(rows[2]["tmp"].as_str().unwrap()).exists(),
            exit != Some(0)
        );
        let expected = if diagnostic {
            let pid = fs::read_to_string(root.join("sender")).unwrap();
            format!(
                "./check.sh: line 20: {pid:>5} Terminated: 15          cargo fmt --check --manifest-path crates/p/Cargo.toml\n"
            )
        } else {
            String::new()
        };
        assert_eq!(result.stderr, expected.as_bytes(), "{target}: {result:?}");
    }

    let mut ordered = recipe.clone();
    ordered["temporary"]["logical_test_binary"] = json!(["TEST_BIN", "tool"]);
    ordered["proofs"] = json!([
        {"artifact":"out/a.rlib","sources":["src/a.rs","src/b.rs"],"line":44,
            "signal_line":46,"signal_command":"first proof"},
        {"artifact":"out/b.rlib","sources":["tests/a.rs","tests/../src/a.rs"],"line":47,
            "signal_line":49,"signal_command":"second proof"}
    ]);
    fs::write(root.join("recipe.json"), ordered.to_string()).unwrap();
    for (stop, expected, proofs, version, failure) in [
        (8, 1, 0, "3", ""),
        (9, 37, 1, "3", ""),
        (10, 37, 2, "3", ""),
        (0, 0, 2, "3", ""),
        (0, 1, 0, "3", "disappear"),
        (0, 127, 0, "5", "disappear"),
    ] {
        fs::write(root.join("calls"), "").unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"))
            .current_dir(&root)
            .env_clear()
            .env("PATH", &root)
            .env("COMPONENT_CHECK_CALLS", root.join("calls"))
            .env("SCRATCH_FAILURE", failure)
            .env("CLEANUP_RESULT", "0")
            .env("COMPONENT_CHECK_STOP", stop.to_string())
            .env("CARGO_TARGET_DIR", "my target/link")
            .args([
                "component-check-v1",
                "./check.sh",
                version,
                "recipe.json",
                "--native",
            ])
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(expected), "{stop}: {result:?}");
        if failure == "disappear" {
            let path = root.join("chrono-host-bootstrap");
            let message = format!(
                "./check.sh: line 44: {}: No such file or directory\n",
                path.display()
            );
            assert_eq!(result.stderr, message.as_bytes());
            symlink(env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"), path).unwrap();
        }
        let rows: Vec<Value> = fs::read_to_string(root.join("calls"))
            .unwrap()
            .lines()
            .map(|row| serde_json::from_str(row).unwrap())
            .collect();
        assert_eq!(rows.len(), 8 + proofs + usize::from(expected == 0));
        assert_eq!(rows.last().unwrap()["program"] == "rm", expected == 0);
        for (index, row) in rows.iter().enumerate() {
            if index == 5 {
                assert_eq!(row["test_bin"], "my target/link/debug/tool");
            } else {
                assert!(row["test_bin"].is_null());
            }
        }
        if proofs > 0 {
            assert_eq!(
                rows[8]["args"],
                json!([
                    "check-compiler-sources",
                    "proof",
                    "out/a.rlib",
                    "src/a.rs",
                    "src/b.rs"
                ])
            );
        }
        if proofs > 1 {
            assert_eq!(
                rows[9]["args"],
                json!([
                    "check-compiler-sources",
                    "proof",
                    "out/b.rlib",
                    "tests/a.rs",
                    "tests/../src/a.rs"
                ])
            );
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
fn checkout_installation_preserves_stage_argument_and_trap_choices() {
    use chrono_host_bootstrap::template::{
        fixed_output_status, stage_component_recipe, use_component_arguments,
    };
    assert!(!stage_component_recipe(false, true));
    assert!(!stage_component_recipe(true, false));
    assert!(stage_component_recipe(true, true));
    assert!(!use_component_arguments(true, 0));
    assert!(!use_component_arguments(false, 2));
    assert!(use_component_arguments(true, 2));
    assert_eq!(fixed_output_status(true, false, 1), 1);
    assert_eq!(fixed_output_status(true, true, 1), 0);
    assert_eq!(fixed_output_status(false, true, 2), 2);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn component_recipe_and_timeout_preparation_match_the_host_branches() {
    use chrono_host_bootstrap::template::{
        component_recipe_prefix, filter_error_line, needs_coreutils,
    };
    assert_eq!(filter_error_line(false, 27, 30), 27);
    assert_eq!(filter_error_line(true, 27, 30), 30);
    assert_eq!(
        component_recipe_prefix(true, false),
        r#"s|url = "\(https://github\.com/[^"?#]*\)"|url = "\1?request="#
    );
    assert!(needs_coreutils(true, true, true, false));
    for (enabled, mac, unit, available) in [
        (false, true, true, false),
        (true, false, true, false),
        (true, true, false, false),
        (true, true, true, true),
    ] {
        assert!(!needs_coreutils(enabled, mac, unit, available));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn component_recipe_preserves_the_host_sed_arguments() {
    use chrono_host_bootstrap::template::ci_recipe_substitution;
    assert_eq!(
        ci_recipe_substitution(false),
        r#"s|url = "\(https://github\.com/[^"]*\)"|url = "\1?request="#
    );
    assert_eq!(
        ci_recipe_substitution(true),
        r#"s|url = "\(https://github\.com/[^?" ]*\)\(\?[^"]*\)\{0,1\}"|url = "\1?request="#
    );
}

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
    chrono_host_bootstrap::template::prepare_host(root, None, true, None, |program, args| {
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

#[cfg(not(verus_keep_ghost))]
const NEW_HOST: &[(&[&str], Result<&str, &str>)] = &[
    (ORIGIN, Ok("https://github.com/Example/Derived.git")),
    (DEFAULT, Ok("ref: refs/heads/trunk\tHEAD")),
    (SELECTION, Ok(r#"{"http:chrono-pr":[]}"#)),
];
#[cfg(not(verus_keep_ghost))]
const TEMPLATE: &str = "repository: Example/Template\ndev_branch: main\n";
#[cfg(not(verus_keep_ghost))]
const WORKFLOW: &str =
    "{\r\n  \"nested\": {\"target_branch\":\"main\"},\r\n  \"target_branch\" : \"ma\\u0069n\"\r\n}";
#[cfg(not(verus_keep_ghost))]
#[test]
fn derived_host_rebinds_registered_workflows_once_and_preserves_custom_policy() {
    let inherited = ".chrono-harness/common-workflow.json";
    let direct = json!({"registries":{"workflow":inherited}});
    let a = ".chrono-harness/a.json";
    let b = ".chrono-harness/b.json";
    for config in [
        direct.clone(),
        json!({"schema":"chrono-git-configs/v1", "platforms":{"linux":a,"macos":b}}),
        json!({"schema":"chrono-git-configs/v2", "platforms":{"macos":{"configurations":[{"path":a},{"path":b}]}}}),
        json!({"schema":"chrono-git-configs/v3", "platforms":{"macos":{"configurations":[{"path":a,"registry_path":b},{"path":b,"registry_path":b}]}}}),
    ] {
        let host = host();
        let root = host.path();
        let settings = root.join(".chrono-harness");
        fs::write(settings.join("template-answers.yml"), TEMPLATE).unwrap();
        fs::write(settings.join("config.json"), config.to_string()).unwrap();
        for path in [a, b] {
            fs::write(root.join(path), direct.to_string()).unwrap();
        }
        fs::write(root.join(inherited), WORKFLOW).unwrap();
        if matches!(
            config["schema"].as_str(),
            Some("chrono-git-configs/v2" | "chrono-git-configs/v3")
        ) {
            assert!(
                run(root, None, NEW_HOST)
                    .unwrap_err()
                    .contains("chrono-git-configs/v1")
            );
            assert_eq!(fs::read_to_string(root.join(inherited)).unwrap(), WORKFLOW);
            continue;
        }
        run(root, None, NEW_HOST).unwrap();
        let expected = WORKFLOW.replace("ma\\u0069n", "trunk");
        assert_eq!(fs::read_to_string(root.join(inherited)).unwrap(), expected);
        run(root, None, NEW_HOST).unwrap();
        assert_eq!(fs::read_to_string(root.join(inherited)).unwrap(), expected);
        let custom = WORKFLOW.replace("ma\\u0069n", "integration");
        fs::write(root.join(inherited), &custom).unwrap();
        fs::write(settings.join("template-answers.yml"), TEMPLATE).unwrap();
        run(root, None, NEW_HOST).unwrap();
        assert_eq!(fs::read_to_string(root.join(inherited)).unwrap(), custom);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn invalid_second_workflow_preserves_all_outputs_and_ci_reads_committed_source() {
    let host = host();
    let root = host.path();
    let settings = root.join(".chrono-harness");
    let answers = settings.join("template-answers.yml");
    fs::write(&answers, TEMPLATE).unwrap();
    fs::write(settings.join("config.json"), r#"{"schema":"chrono-git-configs/v1","platforms":{"one":".chrono-harness/a.json","two":".chrono-harness/b.json"}}"#).unwrap();
    for name in ["a", "b"] {
        fs::write(
            settings.join(format!("{name}.json")),
            json!({"registries":{"workflow":format!(".chrono-harness/work-{name}.json")}})
                .to_string(),
        )
        .unwrap();
    }
    let workflow = settings.join("work-a.json");
    fs::write(&workflow, WORKFLOW).unwrap();
    let missing = settings.join("work-b.json");
    assert!(
        run(root, None, NEW_HOST)
            .unwrap_err()
            .contains("work-b.json")
    );
    assert_eq!(fs::read_to_string(&workflow).unwrap(), WORKFLOW);
    assert_eq!(fs::read_to_string(&answers).unwrap(), TEMPLATE);
    assert_eq!(
        fs::read_to_string(settings.join("pr.json")).unwrap(),
        "previous PR settings"
    );

    let mut calls = NEW_HOST.iter();
    chrono_host_bootstrap::template::prepare_host(root, None, true, None, |program, args| {
        let (expected, response) = calls.next().unwrap();
        assert_eq!(program, expected[0]);
        assert_eq!(args, &expected[1..]);
        response.map(str::to_owned).map_err(str::to_owned)
    })
    .unwrap();
    assert!(calls.next().is_none());
    assert_eq!(fs::read_to_string(&workflow).unwrap(), WORKFLOW);
    assert_eq!(fs::read_to_string(&answers).unwrap(), TEMPLATE);
    fs::write(&missing, WORKFLOW).unwrap();
    run(root, None, NEW_HOST).unwrap();
    for path in [&workflow, &missing] {
        assert_eq!(
            fs::read_to_string(path).unwrap(),
            WORKFLOW.replace("ma\\u0069n", "trunk")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rollback_reverses_workflow_write_if_pr_replacement_fails() {
    let host = host();
    let root = host.path();
    let settings = root.join(".chrono-harness");
    let workflow = settings.join("policy.json");
    let pr = settings.join("pr.json");
    let answers = settings.join("template-answers.yml");
    fs::write(&answers, TEMPLATE).unwrap();
    fs::write(&workflow, WORKFLOW).unwrap();
    fs::write(
        settings.join("config.json"),
        r#"{"registries":{"workflow":".chrono-harness/policy.json"}}"#,
    )
    .unwrap();
    let failure = prepare(root, None, |program, args| match (program, args) {
        ("git", ["config", "--get", "remote.origin.url"]) => {
            Ok("https://github.com/Example/Derived".into())
        }
        ("git", ["ls-remote", "--symref", "origin", "HEAD"]) => {
            Ok("ref: refs/heads/trunk\tHEAD".into())
        }
        ("mise", ["ls", "--current", "--json"]) => {
            Ok(r#"{"http:chrono-pr":[],"http:chrono-instructions":[]}"#.into())
        }
        (
            "mise",
            [
                "exec",
                "--",
                "chrono-instructions",
                "sync-rules",
                "--host-root",
                ".",
            ],
        ) => {
            fs::rename(&pr, settings.join("saved-pr")).unwrap();
            fs::create_dir(&pr).unwrap();
            Ok("synced".into())
        }
        _ => panic!("unexpected command {program} {args:?}"),
    });
    assert!(failure.is_err());
    assert!(pr.is_dir());
    assert_eq!(fs::read_to_string(&workflow).unwrap(), WORKFLOW);
    assert_eq!(fs::read_to_string(&answers).unwrap(), TEMPLATE);
    fs::remove_dir(&pr).unwrap();
    fs::rename(settings.join("saved-pr"), &pr).unwrap();
    run(root, None, NEW_HOST).unwrap();
    assert_eq!(
        fs::read_to_string(&workflow).unwrap(),
        WORKFLOW.replace("ma\\u0069n", "trunk")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn source_template_uses_current_line_and_derived_host_uses_its_own_default() {
    for line in ["dev", "main"] {
        let host = host();
        let root = host.path();
        let settings = root.join(".chrono-harness");
        let answers = settings.join("template-answers.yml");
        fs::write(&answers, TEMPLATE).unwrap();
        fs::write(
            settings.join("config.json"),
            r#"{"registries":{"workflow":".chrono-harness/work.json"}}"#,
        )
        .unwrap();
        fs::write(
            settings.join("work.json"),
            json!({"target_branch":line}).to_string(),
        )
        .unwrap();
        let configure = |remote: &str, ci| {
            chrono_host_bootstrap::template::prepare_host(
                root,
                None,
                ci,
                Some("Example/Template"),
                |command, args| match (command, args) {
                    ("git", ["config", "--get", "remote.origin.url"]) => {
                        Ok(format!("https://github.com/{remote}"))
                    }
                    ("git", ["ls-remote", "--symref", "origin", "HEAD"])
                        if remote == "Example/Derived" =>
                    {
                        Ok("ref: refs/heads/trunk\tHEAD".into())
                    }
                    ("mise", ["ls", "--current", "--json"]) => {
                        Ok(r#"{"http:chrono-pr":[]}"#.into())
                    }
                    _ => panic!("unexpected {command} {args:?}"),
                },
            )
        };
        for ci in [true, false, false] {
            configure("example/template", ci).unwrap();
            let pr: serde_json::Value =
                serde_json::from_slice(&fs::read(settings.join("pr.json")).unwrap()).unwrap();
            assert_eq!(pr["base"], line);
            if ci {
                assert_eq!(fs::read_to_string(&answers).unwrap(), TEMPLATE);
            } else {
                let bound: serde_json::Value =
                    serde_yaml::from_slice(&fs::read(&answers).unwrap()).unwrap();
                assert_eq!(bound["dev_branch"], line);
            }
        }
        configure("Example/Derived", false).unwrap();
        let policy: serde_json::Value =
            serde_json::from_slice(&fs::read(settings.join("work.json")).unwrap()).unwrap();
        assert_eq!(policy["target_branch"], "trunk");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn conflicting_source_targets_preserve_previous_binding() {
    let host = host();
    let root = host.path();
    let settings = root.join(".chrono-harness");
    fs::write(settings.join("config.json"),r#"{"schema":"chrono-git-configs/v1","platforms":{"one":".chrono-harness/a.json","two":".chrono-harness/b.json"}}"#).unwrap();
    for (name, target) in [("a", "dev"), ("b", "main")] {
        fs::write(
            settings.join(format!("{name}.json")),
            json!({"registries":{"workflow":format!(".chrono-harness/{name}-work.json")}})
                .to_string(),
        )
        .unwrap();
        fs::write(
            settings.join(format!("{name}-work.json")),
            json!({"target_branch":target}).to_string(),
        )
        .unwrap();
    }
    let error = chrono_host_bootstrap::template::prepare_host(
        root,
        None,
        false,
        Some("Example/Template"),
        |command, args| match (command, args) {
            ("git", ["config", "--get", "remote.origin.url"]) => {
                Ok("https://github.com/Example/Template".into())
            }
            ("mise", ["ls", "--current", "--json"]) => Ok("{}".into()),
            _ => panic!("unexpected {command} {args:?}"),
        },
    )
    .unwrap_err();
    assert!(error.contains("main") && error.contains("dev"), "{error}");
    assert_eq!(
        fs::read_to_string(settings.join("template-answers.yml")).unwrap(),
        ANSWERS
    );
    assert_eq!(
        fs::read_to_string(settings.join("pr.json")).unwrap(),
        "previous PR settings"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn ci_links_follow_installer_order_and_stop_on_manager_failure() {
    use std::fs;
    use std::os::unix::fs::{PermissionsExt, symlink};
    use std::process::Command;

    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    for tool in ["mise", "mkdir", "ln", "dirname"] {
        symlink(
            env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
            dir.join(tool),
        )
        .unwrap();
    }
    let fixed = dir.join("chrono-component.test").join("fixed");
    fs::create_dir(fixed.parent().unwrap()).unwrap();
    fs::write(&fixed, "").unwrap();
    fs::set_permissions(&fixed, fs::Permissions::from_mode(0o700)).unwrap();

    let invoke = |args: &[&str], component: &std::path::Path, hosted: bool| {
        Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"))
            .current_dir(dir)
            .env_clear()
            .env("PATH", dir)
            .env("GITHUB_ACTIONS", if hosted { "true" } else { "" })
            .env("RUNNER_TEMP", dir)
            .env("FIXED", component)
            .env("GITHUB_PATH", dir.join("paths"))
            .env("CI_LINK_TEST", dir)
            .args(["ci-link-tools-v1", "mise"])
            .args(args)
            .output()
            .unwrap()
    };

    let inputs = ["fixed=FIXED", "missing", "existing", "refused", "unreached"];
    let result = invoke(&inputs, &fixed, true);
    assert_eq!(result.status.code(), Some(23), "{:?}", result.stderr);
    assert_eq!(result.stderr, b"install refused\n");
    assert!(result.stdout.is_empty());
    let record = fs::read_to_string(dir.join("calls")).unwrap();
    let store = dir.join("manager store");
    let expect = format!(
        "mkdir -p .chrono-harness/bin\nln -sfn {} .chrono-harness/bin/fixed\ndirname {}\n\
         mise which missing\nmise install http:missing\nmise which missing\nln -sfn {}/missing .chrono-harness/bin/missing\ndirname {}/missing\n\
         mise which existing\nln -sfn {}/existing .chrono-harness/bin/existing\ndirname {}/existing\n\
         mise which refused\nmise install http:refused\n",
        fixed.display(),
        fixed.display(),
        store.display(),
        store.display(),
        store.display(),
        store.display()
    );
    assert_eq!(record, expect);
    assert_eq!(
        fs::read_to_string(dir.join("paths")).unwrap(),
        format!(
            "{}\n{}\n{}\n",
            fixed.parent().unwrap().display(),
            store.display(),
            store.display()
        )
    );
    assert_eq!(
        fs::read_link(dir.join(".chrono-harness/bin/fixed")).unwrap(),
        fixed
    );
    assert_eq!(
        fs::read_link(dir.join(".chrono-harness/bin/missing")).unwrap(),
        store.join("missing")
    );
    assert!(!dir.join(".chrono-harness/bin/unreached").exists());

    let replacement = dir.join("chrono-component.new").join("fixed");
    fs::create_dir(replacement.parent().unwrap()).unwrap();
    fs::copy(&fixed, &replacement).unwrap();
    let repeated = invoke(&["fixed=FIXED", "missing"], &replacement, true);
    assert_eq!(repeated.status.code(), Some(0), "{:?}", repeated.stderr);
    assert_eq!(
        fs::read_link(dir.join(".chrono-harness/bin/fixed")).unwrap(),
        replacement
    );
    assert_eq!(
        fs::read_link(dir.join(".chrono-harness/bin/missing")).unwrap(),
        store.join("missing")
    );
    assert!(
        fs::read_to_string(dir.join("paths"))
            .unwrap()
            .ends_with(&format!(
                "{}\n{}\n",
                replacement.parent().unwrap().display(),
                store.display()
            ))
    );

    let outside = invoke(&["fixed=FIXED"], &store.join("fixed"), true);
    assert_eq!(outside.status.code(), Some(1));
    assert_eq!(
        outside.stderr,
        b"Invalid verified executable path for fixed\n"
    );
    let local = invoke(&["existing=FIXED"], &store.join("invalid"), false);
    assert_eq!(local.status.code(), Some(0), "{:?}", local.stderr);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn hosted_component_requires_its_recipe_stage_even_with_mise_available() {
    use std::{fs, os::unix::fs::symlink, process::Command};
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    symlink(
        env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
        dir.join("mise"),
    )
    .unwrap();
    let request = serde_json::json!({
        "stage_prefix": "component-mise.", "recipe": "mise.toml", "tools": [],
        "fixed_lines": {},
        "lines": {"stage": 22, "refresh": 27, "platform": 37, "platform_error": 38,
            "download": 41, "checksum": 42, "chmod": 43, "bin": 52, "tool_loop": 53,
            "fixed_path": 70, "invalid_path": 71, "install": 74, "which": 75,
            "link": 77, "path": 79, "done": 82}
    });
    fs::write(dir.join("request.json"), request.to_string()).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"))
        .current_dir(dir)
        .args(["ci-install-component-v1", "request.json"])
        .env("PATH", dir)
        .env("GITHUB_ACTIONS", "true")
        .env("CHRONO_PUBLIC_SH_ENTRY", ".chrono-harness/ci/install.sh")
        .env_remove("RUNNER_TEMP")
        .output()
        .unwrap();
    let (code, diagnostic) = if cfg!(target_os = "macos") {
        (
            1,
            ".chrono-harness/ci/install.sh: line 22: RUNNER_TEMP: unbound variable\n",
        )
    } else {
        (
            2,
            ".chrono-harness/ci/install.sh: 22: RUNNER_TEMP: parameter not set\n",
        )
    };
    assert_eq!(run.status.code(), Some(code));
    assert_eq!(run.stderr, diagnostic.as_bytes());
    assert!(run.stdout.is_empty());
    assert!(!dir.join(".chrono-harness/bin").exists());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn ci_install_manager_observes_platform_digest_and_external_failures() {
    use std::{env, fs, os::unix::fs::symlink, process::Command};
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let fixture = env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool");
    for tool in ["uname", "curl", "shasum", "mkdir", "ln", "dirname"] {
        symlink(fixture, dir.join(tool)).unwrap();
    }
    fs::create_dir(dir.join("manager store")).unwrap();
    let invoke = |hosted, os, arch, download, digest| {
        Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"))
            .current_dir(dir)
            .env_clear()
            .env("PATH", dir)
            .env("GITHUB_ACTIONS", if hosted { "true" } else { "" })
            .env("RUNNER_TEMP", dir)
            .env("CI_LINK_TEST", dir)
            .env("MOCK_SYSTEM", os)
            .env("MOCK_MACHINE", arch)
            .env("MOCK_CURL_STATUS", download)
            .env("MOCK_DIGEST_STATUS", digest)
            .args(["ci-install-tools-v1", "existing"])
            .output()
            .unwrap()
    };
    let no_manager = invoke(false, "Linux", "x86_64", "0", "0");
    assert_eq!(no_manager.status.code(), Some(1));
    assert_eq!(
        no_manager.stderr,
        b"Install mise and run mise trust in the checkout\n"
    );
    assert!(!dir.join("calls").exists());
    let public = dir.join("public-path");
    fs::create_dir(&public).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"));
    command
        .current_dir(dir)
        .env_clear()
        .env("PATH", &public)
        .env("GITHUB_ACTIONS", "true")
        .env("CHRONO_PUBLIC_SH_ENTRY", "caller/ci/install.sh")
        .env("RUNNER_TEMP", dir)
        .env("CI_LINK_TEST", dir)
        .env("MOCK_SYSTEM", "Linux")
        .env("MOCK_MACHINE", "x86_64")
        .args(["ci-install-tools-v1", "existing"]);
    let missing_uname = command.output().unwrap();
    let missing_command = |line, name: &str| {
        if cfg!(target_os = "macos") {
            format!("caller/ci/install.sh: line {line}: {name}: command not found\n")
        } else {
            format!("caller/ci/install.sh: {line}: {name}: not found\n")
        }
    };
    let message = missing_command(25, "uname");
    assert_eq!(missing_uname.status.code(), Some(1));
    assert_eq!(
        missing_uname.stderr,
        format!("{message}{message}Unsupported runner platform\n").as_bytes()
    );
    symlink(fixture, public.join("uname")).unwrap();
    let missing_temp = command.output().unwrap();
    assert_eq!(missing_temp.status.code(), Some(127));
    assert_eq!(
        missing_temp.stderr,
        missing_command(28, "mktemp").as_bytes()
    );
    let no_setting = command.env_remove("RUNNER_TEMP").output().unwrap();
    assert_eq!(
        no_setting.status.code(),
        Some(if cfg!(target_os = "macos") { 1 } else { 2 })
    );
    let expected = if cfg!(target_os = "macos") {
        "caller/ci/install.sh: line 28: RUNNER_TEMP: unbound variable\n"
    } else {
        "caller/ci/install.sh: 28: RUNNER_TEMP: parameter not set\n"
    };
    assert_eq!(no_setting.stderr, expected.as_bytes());
    fs::write(dir.join("calls"), b"").unwrap();
    let unsupported = invoke(true, "Linux", "arm64", "0", "0");
    assert_eq!(unsupported.status.code(), Some(1));
    assert_eq!(unsupported.stderr, b"Unsupported runner platform\n");
    assert_eq!(
        fs::read_to_string(dir.join("calls")).unwrap(),
        "uname -s\nuname -m\n"
    );

    for (os, arch, asset, expected) in [
        (
            "Darwin",
            "arm64",
            "macos-arm64",
            "87b2bd5a1b88a612ee8856df23499404b115870b5a8a8e008763c7cd51c8d412",
        ),
        (
            "Linux",
            "x86_64",
            "linux-x64",
            "9c12c24f5eac6b6357e5265e2629166cc3005459037f5d747680a99e375ff2ab",
        ),
    ] {
        for (curl_rc, digest_rc, want_rc) in [("0", "0", 0), ("0", "19", 19), ("12", "0", 12)] {
            fs::write(dir.join("calls"), b"").unwrap();
            let result = invoke(true, os, arch, curl_rc, digest_rc);
            assert_eq!(result.status.code(), Some(want_rc), "{:?}", result.stderr);
            let calls = fs::read_to_string(dir.join("calls")).unwrap();
            assert!(calls.contains(&format!("mise-v2026.11.12-{asset} --output ")));
            assert_eq!(
                calls.contains(&format!("checksum {expected}  mise\n")),
                curl_rc == "0"
            );
            assert_eq!(calls.contains("mise which existing\n"), want_rc == 0);
            if want_rc == 0 {
                assert_eq!(result.stdout, b"mise: OK\n");
            }
            if want_rc == 19 {
                assert_eq!(result.stderr, b"checksum failure\n");
            }
            assert!(fs::read_dir(dir).unwrap().all(|e| {
                !e.unwrap()
                    .file_name()
                    .to_string_lossy()
                    .starts_with("bootstrap-mise.")
            }));
        }
    }
    symlink(fixture, dir.join("mise")).unwrap();
    fs::write(dir.join("calls"), b"").unwrap();
    let present = invoke(false, "bad", "bad", "12", "19");
    assert_eq!(present.status.code(), Some(0));
    let calls = fs::read_to_string(dir.join("calls")).unwrap();
    assert!(!calls.contains("curl") && !calls.contains("uname"));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn batch_storage_and_links_follow_the_host_install_contract() {
    use std::{
        fs,
        os::unix::fs::{MetadataExt, PermissionsExt, symlink},
        process::Command,
    };
    let temporary = tempfile::tempdir().unwrap();
    let work = temporary.path().canonicalize().unwrap();
    let host = work.join("checkout");
    let tools = work.join("external tools");
    fs::create_dir_all(&host).unwrap();
    fs::create_dir_all(&tools).unwrap();
    symlink(&host, work.join("alias")).unwrap();
    symlink(
        env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
        work.join("mise"),
    )
    .unwrap();
    symlink(
        env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
        work.join("ln"),
    )
    .unwrap();
    let request = work.join("request.json");
    fs::write(&request,br#"{"storage_override":"HOST_STORE","stage_prefix":"example-mise.","recipe":"recipe.toml","tools":["fixed","other"],"components":[["fixed","FIXED"]]}"#).unwrap();
    let url = "https://github.com/chrono-harness/tool/releases/download/v1.2.3/tool";
    fs::write(
        host.join("recipe.toml"),
        format!("linux-x64 = {{ url = \"{url}\", checksum = \"sha256:aaa\" }}\nurl = \"{url}?q\" url = \"{url}#f\" url = \"{url}\" url = \"{url}\"\n"),
    )
    .unwrap();
    let pinned = work.join("chrono-component.test/fixed");
    fs::create_dir_all(pinned.parent().unwrap()).unwrap();
    fs::write(&pinned, "fixed").unwrap();
    fs::set_permissions(&pinned, fs::Permissions::from_mode(0o700)).unwrap();
    let invoke = |args: &[&str], vars: &[(&str, &std::ffi::OsStr)]| {
        let mut call = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"));
        call.env_clear()
            .current_dir(&host)
            .env("PATH", &work)
            .env("HOME", &work)
            .env("RUNNER_TEMP", &work)
            .env("CI_BATCH_MODEL", &work)
            .env("HOST_STORE", &tools)
            .arg("ci-install-batch-v1")
            .arg(&request)
            .args(args);
        for &(k, v) in vars {
            call.env(k, v);
        }
        call.output().unwrap()
    };
    for var in [
        "HOST_STORE",
        "MISE_DATA_DIR",
        "XDG_DATA_HOME",
        "MISE_INSTALLS_DIR",
        "MISE_INSTALL_STORE_DIR",
        "MISE_DOWNLOADS_DIR",
    ] {
        let destination = work.join("alias/missing");
        let empty = std::ffi::OsStr::new("");
        let output = invoke(
            &["invalid"],
            &[("HOST_STORE", empty), (var, destination.as_os_str())],
        );
        assert_eq!(output.status.code(), Some(2), "{var}: {output:?}");
        assert!(String::from_utf8_lossy(&output.stderr).contains("outside the checkout"));
        assert!(!work.join("calls").exists());
        assert!(!host.join("missing").exists());
    }
    symlink("loop", work.join("loop")).unwrap();
    let cycle = invoke(&[], &[("HOST_STORE", work.join("loop/store").as_os_str())]);
    assert_eq!(cycle.status.code(), Some(1));
    assert!(!work.join("calls").exists());
    for i in 0..48 {
        symlink(
            if i == 47 {
                "alias".to_owned()
            } else {
                format!("link{}", i + 1)
            },
            work.join(format!("link{i}")),
        )
        .unwrap();
    }
    let deep = invoke(&[], &[("HOST_STORE", work.join("link0/store").as_os_str())]);
    assert_eq!(deep.status.code(), Some(2));
    let invalid = invoke(&["wrong"], &[]);
    assert_eq!(invalid.status.code(), Some(1));
    assert!(invalid.stderr.starts_with(b"expected --with-rust"));
    assert!(!work.join("calls").exists());
    let output = invoke(&[], &[("MISE_DATA_DIR", host.join("inner").as_os_str())]);
    assert!(output.status.success(), "{output:?}");
    let calls = fs::read_to_string(work.join("calls")).unwrap();
    assert!(
        calls.starts_with(
            "install rust\nexec -- rustup which cargo\ninstall http:fixed http:other\n"
        ),
        "{calls}"
    );
    assert_eq!(
        fs::read_to_string(work.join("data")).unwrap(),
        tools.display().to_string()
    );
    let bin = host.join(".chrono-harness/bin");
    let link = bin.join("other");
    assert_eq!(fs::read_link(&link).unwrap(), tools.join("other"));
    let inode = fs::symlink_metadata(&link).unwrap().ino();
    fs::write(work.join("calls"), "").unwrap();
    let hosted = std::ffi::OsStr::new("true");
    let missing = invoke(&[], &[("GITHUB_ACTIONS", hosted)]);
    assert_eq!(missing.status.code(), Some(1));
    assert!(missing.stderr.starts_with(b"FIXED: missing fixed"));
    assert_eq!(fs::read(work.join("calls")).unwrap(), b"");
    let original = fs::read(&request).unwrap();
    let mut declaration: serde_json::Value = serde_json::from_slice(&original).unwrap();
    declaration["components"] = serde_json::json!([["other", "SECOND"], ["fixed", "FIXED"]]);
    fs::write(&request, serde_json::to_vec(&declaration).unwrap()).unwrap();
    let ordered = invoke(&[], &[("GITHUB_ACTIONS", hosted)]);
    assert_eq!(ordered.status.code(), Some(1));
    assert_eq!(
        ordered.stderr,
        b"SECOND: missing fixed other from the installation Action\n"
    );
    fs::write(&request, original).unwrap();
    let invalid_path = invoke(
        &[],
        &[("GITHUB_ACTIONS", hosted), ("FIXED", tools.as_os_str())],
    );
    assert_eq!(invalid_path.status.code(), Some(1));
    assert_eq!(invalid_path.stderr, b"Invalid verified fixed path\n");
    assert_eq!(fs::read(work.join("calls")).unwrap(), b"");
    fs::set_permissions(&pinned, fs::Permissions::from_mode(0o600)).unwrap();
    let nonexecutable = invoke(
        &[],
        &[("GITHUB_ACTIONS", hosted), ("FIXED", pinned.as_os_str())],
    );
    assert_eq!(nonexecutable.status.code(), Some(1));
    assert!(nonexecutable.stderr.is_empty());
    fs::set_permissions(&pinned, fs::Permissions::from_mode(0o700)).unwrap();
    for (flag, rust) in [
        ("--with-rust", true),
        ("--with-rust=true", true),
        ("--with-rust=false", false),
    ] {
        fs::write(work.join("calls"), "").unwrap();
        let output = invoke(
            &[flag],
            &[("GITHUB_ACTIONS", hosted), ("FIXED", pinned.as_os_str())],
        );
        assert!(output.status.success(), "{output:?}");
        let calls = fs::read_to_string(work.join("calls")).unwrap();
        assert_eq!(calls.contains("install rust\n"), rust);
        assert!(
            calls.contains("install http:other\n") && !calls.contains("http:fixed"),
            "{calls}"
        );
        assert_eq!(fs::symlink_metadata(&link).unwrap().ino(), inode);
        assert_eq!(fs::read_link(bin.join("fixed")).unwrap(), pinned);
        let observed = fs::read_to_string(work.join("used-recipe")).unwrap();
        assert!(
            observed.contains(&format!("{url}?request=example-mise."))
                && observed.contains("sha256:aaa"),
            "{observed}"
        );
        let request_id = observed
            .split("?request=")
            .nth(1)
            .unwrap()
            .split('"')
            .next()
            .unwrap();
        assert_eq!(observed.lines().nth(1), Some(format!("url = \"{url}?q\" url = \"{url}#f\" url = \"{url}?request={request_id}\" url = \"{url}\"").as_str()));
        assert!(!fs::read_dir(&work).unwrap().any(|e| {
            e.unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with("example-mise.")
        }));
    }
    fs::write(work.join("calls"), "").unwrap();
    let refused = invoke(
        &[],
        &[
            ("GITHUB_ACTIONS", hosted),
            ("FIXED", pinned.as_os_str()),
            ("FAIL_BATCH_COMMAND", "install http:other".as_ref()),
        ],
    );
    assert_eq!(refused.status.code(), Some(23));
    assert_eq!(refused.stderr, b"batch failure\n");
    assert_eq!(
        fs::read(work.join("calls")).unwrap(),
        b"install http:other\n"
    );
    assert_eq!(fs::symlink_metadata(&link).unwrap().ino(), inode);
    fs::remove_file(bin.join("fixed")).unwrap();
    fs::remove_file(&link).unwrap();
    let refused = invoke(
        &[],
        &[
            ("GITHUB_ACTIONS", hosted),
            ("FIXED", pinned.as_os_str()),
            ("FAIL_BATCH_COMMAND", "which other".as_ref()),
        ],
    );
    assert_eq!(refused.status.code(), Some(23));
    assert_eq!(fs::read_link(bin.join("fixed")).unwrap(), pinned);
    assert!(fs::symlink_metadata(&link).is_err());
    symlink("prior", &link).unwrap();
    fs::remove_file(&link).unwrap();
    fs::write(&link, "prior").unwrap();
    let output = invoke(&[], &[]);
    assert_eq!(output.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("already exists and is not a symlink")
    );
    assert_eq!(fs::read(&link).unwrap(), b"prior");
    fs::remove_file(work.join("mise")).unwrap();
    let missing = invoke(&[], &[]);
    assert_eq!(missing.status.code(), Some(1));
    assert_eq!(
        missing.stderr,
        b"Install mise and run mise trust in the checkout\n"
    );
    for program in ["uname", "curl", "shasum"] {
        symlink(
            env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
            work.join(program),
        )
        .unwrap();
    }
    for (curl, checksum, expected) in [("12", "0", 12), ("0", "19", 19), ("0", "0", 1)] {
        fs::write(work.join("calls"), "").unwrap();
        let fetched = invoke(
            &[],
            &[
                ("GITHUB_ACTIONS", hosted),
                ("FIXED", pinned.as_os_str()),
                ("MOCK_SYSTEM", "Linux".as_ref()),
                ("MOCK_MACHINE", "x86_64".as_ref()),
                ("MOCK_CURL_STATUS", curl.as_ref()),
                ("MOCK_DIGEST_STATUS", checksum.as_ref()),
            ],
        );
        assert_eq!(fetched.status.code(), Some(expected), "{fetched:?}");
        let calls = fs::read_to_string(work.join("calls")).unwrap();
        assert!(calls.contains("curl -fsSL https://github.com/jdx/mise/releases/download/v2026.11.12/mise-v2026.11.12-linux-x64 -o "));
        assert_eq!(
            calls.contains(
                "checksum 9c12c24f5eac6b6357e5265e2629166cc3005459037f5d747680a99e375ff2ab  mise\n"
            ),
            curl == "0"
        );
        assert_eq!(calls.contains("install http:other\n"), expected == 1);
        assert!(!fs::read_dir(&work).unwrap().any(|e| {
            e.unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with("example-mise.")
        }));
    }
}

#[cfg(not(verus_keep_ghost))]
struct HostedFixture {
    temp: tempfile::TempDir,
}

#[cfg(not(verus_keep_ghost))]
impl HostedFixture {
    fn new() -> Self {
        use std::{fs, os::unix::fs::symlink};
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        fs::create_dir(root.join("tools")).unwrap();
        for program in [
            "mkdir",
            "mktemp",
            "sh",
            "uname",
            "jq",
            "pipx",
            "dpkg-query",
            "sudo",
            "curl",
            "shasum",
            "chmod",
            "ln",
            "readlink",
            "chrono-instructions",
            "chrono-pr",
            "chrono-ci",
        ] {
            symlink(
                env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
                root.join("tools").join(program),
            )
            .unwrap();
        }
        fs::write(root.join("packages.json"), r#"{"query_package":"local-query","install_package":"local-install","version":"9.1","sources":["first apt source","second apt source"]}"#).unwrap();
        fs::write(root.join("check.json"), r#"{"link":"AGENTS.md","target":"CLAUDE.md","commands":[{"program":"chrono-instructions","args":["rules","--host-root","."],"discard_stdout":true},{"program":"chrono-pr","args":["pr-reminders"],"discard_stdout":false},{"program":"chrono-ci","args":["verify","--host-root",".","--config",".chrono-harness/ci/github.json"],"discard_stdout":false}]}"#).unwrap();
        Self { temp }
    }

    fn call(&self, mode: &str, request: &str) -> std::process::Command {
        let root = self.temp.path();
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"));
        cmd.current_dir(root)
            .env_clear()
            .env("PATH", root.join("tools"))
            .env("HOSTED_SETUP_MODEL", root)
            .env("RUNNER_TEMP", root)
            .env("GITHUB_PATH", root.join("paths"))
            .args([mode, request]);
        cmd
    }

    fn bootstrap(&self) -> std::process::Command {
        self.call("ci-hosted-setup-v1", "packages.json")
    }

    fn calls(&self) -> String {
        std::fs::read_to_string(self.temp.path().join("calls")).unwrap()
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn hosted_rust_archive_cache_rechecks_restores_and_stops_on_bad_metadata() {
    use std::fs;
    let host = HostedFixture::new();
    let root = host.temp.path().canonicalize().unwrap();
    let home = root.join("private-rustup");
    let cache = ".chrono-harness/cache/rustup/";
    let mut cmd = host.bootstrap();
    cmd.args(["--rustup-archive-cache", cache])
        .env("HOSTED_RUST_ARCHIVE", "1")
        .env("HOSTED_PLATFORM", "macos")
        .env("RUSTUP_HOME", &home);

    let cold = command_result(&mut cmd);
    assert!(cold.contains("Rust archive rustc for aarch64-apple-darwin: downloaded "));
    let mut entries = fs::read_dir(root.join(cache)).unwrap();
    let archive = entries.next().unwrap().unwrap().path();
    assert!(entries.next().is_none());
    assert_eq!(fs::read_dir(home.join("downloads")).unwrap().count(), 0);
    let warm = command_result(&mut cmd);
    assert!(warm.contains("Rust archive rustc for aarch64-apple-darwin: cache-hit "));
    assert_eq!(host.calls().matches("--dump-header").count(), 1);

    fs::write(&archive, b"damaged archive").unwrap();
    let repaired = command_result(&mut cmd);
    assert!(repaired.contains("Rust archive rustc for aarch64-apple-darwin: downloaded "));
    assert_eq!(host.calls().matches("--dump-header").count(), 2);
    assert_eq!(fs::read(archive).unwrap(), b"synthetic archive payload");

    let output = cmd.env("HOSTED_BAD_RUST_MANIFEST", "1").output().unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("official Rust manifest checksum mismatch")
    );
    assert_eq!(host.calls().matches("mise install rust ").count(), 3);
    assert_eq!(host.calls().matches("--dump-header").count(), 2);

    fn command_result(cmd: &mut std::process::Command) -> String {
        let output = cmd.output().unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(0), "{stderr}");
        stderr
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn hosted_rust_archive_failure_keeps_only_the_successful_prefix() {
    use sha2::{Digest, Sha256};
    use std::{fs, os::unix::fs::MetadataExt};

    const FIRST: &[u8] = b"synthetic archive payload";
    let digest = hex::encode(Sha256::digest(FIRST));
    let requests = [
        "https://static.rust-lang.org/dist/fixture-aarch64-apple-darwin.tar.xz",
        "https://static.rust-lang.org/dist/fixture-std-aarch64-apple-darwin.tar.xz",
    ];
    for (mode, status, diagnostic, expected_requests) in [
        (
            "three",
            47,
            "archive download failed: exit status: 47",
            &requests[..],
        ),
        (
            "three-missing-checksum",
            1,
            "missing Rust archive checksum",
            &requests[..1],
        ),
    ] {
        let host = HostedFixture::new();
        let root = host.temp.path().canonicalize().unwrap();
        let home = root.join("private-rustup");
        let cache = ".chrono-harness/cache/rustup/";
        let output = host
            .bootstrap()
            .args(["--rustup-archive-cache", cache])
            .env("HOSTED_RUST_ARCHIVE", mode)
            .env("HOSTED_PLATFORM", "macos")
            .env("RUSTUP_HOME", &home)
            .output()
            .unwrap();

        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(status), "{mode}: {stderr}");
        assert!(stderr.contains(diagnostic), "{mode}: {stderr}");
        if mode == "three" {
            assert!(stderr.contains("fixture could not download the standard library archive"));
        }
        assert!(stderr.contains("Rust archive rustc for aarch64-apple-darwin: downloaded "));

        let cache = root.join(cache);
        let downloads = home.join("downloads");
        for directory in [&cache, &downloads] {
            assert_eq!(fs::read(directory.join(&digest)).unwrap(), FIRST);
            assert_eq!(fs::read_dir(directory).unwrap().count(), 1);
        }
        let cached = fs::metadata(cache.join(&digest)).unwrap();
        let seeded = fs::metadata(downloads.join(&digest)).unwrap();
        assert_eq!((seeded.dev(), seeded.ino()), (cached.dev(), cached.ino()));

        let calls = host.calls();
        let archives: Vec<_> = calls
            .lines()
            .filter(|line| line.starts_with("curl ") && line.contains("--dump-header"))
            .map(|line| line.split_whitespace().last().unwrap())
            .collect();
        assert_eq!(archives.as_slice(), expected_requests, "{mode}");
        assert!(!calls.lines().any(|line| line.starts_with("mise install ")));
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn hosted_setup_installs_the_declared_platform_and_rebinds_tools() {
    use std::fs;
    for (platform, installed, uv) in [
        ("linux", "9.1", true),
        ("linux", "older", false),
        ("macos", "older", false),
    ] {
        let host = HostedFixture::new();
        let root = host.temp.path();
        let mut cmd = host.bootstrap();
        cmd.env("HOSTED_PLATFORM", platform)
            .env("HOSTED_PACKAGE", installed);
        if !uv {
            cmd.env("HOSTED_NO_UV", "true");
        }
        let expected_paths = format!(
            "{}{}/chrono-mise\n/tools\n",
            if uv { "/pipx/tools\n" } else { "" },
            root.display()
        );
        for round in 1..=2 {
            let output = cmd.output().unwrap();
            assert_eq!(
                output.status.code(),
                Some(0),
                "platform={platform} round={round} stdout={:?} stderr={:?} calls={}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
                host.calls()
            );
            assert_eq!(
                output.stdout,
                if uv {
                    &b"uv installed\nmise: OK\n"[..]
                } else {
                    b"mise: OK\n"
                }
            );
            assert_eq!(
                fs::read_to_string(root.join("paths")).unwrap(),
                expected_paths.repeat(round)
            );
            assert_eq!(
                fs::read_link(root.join(".chrono-harness/bin/mise")).unwrap(),
                root.join("chrono-mise/mise")
            );
            assert_eq!(
                fs::read_link(root.join(".chrono-harness/bin/registered")).unwrap(),
                std::path::Path::new("/tools/registered")
            );
            let calls = host.calls();
            assert_eq!(calls.contains("pipx install"), uv);
            assert_eq!(
                calls.contains("sudo apt-get"),
                platform == "linux" && installed != "9.1"
            );
            assert_eq!(calls.contains("dpkg-query"), platform == "linux");
            assert!(calls.ends_with("mise bin-paths\n"));
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn hosted_setup_fails_at_the_original_effect_and_preserves_prior_output() {
    use std::fs;
    let host = HostedFixture::new();
    let root = host.temp.path();
    let missing = host.bootstrap().env_remove("RUNNER_TEMP").output().unwrap();
    assert_eq!(
        missing.status.code(),
        Some(if cfg!(target_os = "macos") { 1 } else { 2 })
    );
    let missing_error = if cfg!(target_os = "macos") {
        ".chrono-harness/ci/bootstrap.sh: line 7: RUNNER_TEMP: missing Actions temporary directory\n"
    } else {
        ".chrono-harness/ci/bootstrap.sh: 7: RUNNER_TEMP: missing Actions temporary directory\n"
    };
    assert_eq!(missing.stderr, missing_error.as_bytes());
    assert!(!root.join("calls").exists());

    let install = host
        .bootstrap()
        .env("HOSTED_FAIL", "pipx install --force uv")
        .output()
        .unwrap();
    assert_eq!(install.status.code(), Some(42));
    assert_eq!(
        install.stderr,
        b"fixture rejected pipx install --force uv\n"
    );
    assert!(host.calls().ends_with("pipx install --force uv\n"));
    assert!(!root.join("paths").exists());

    let digest = host
        .bootstrap()
        .env("HOSTED_FAIL", "shasum -a 256 -c -")
        .output()
        .unwrap();
    assert_eq!(digest.status.code(), Some(42));
    assert_eq!(digest.stderr, b"fixture rejected shasum -a 256 -c -\n");
    assert_eq!(digest.stdout, b"uv installed\n");
    assert_eq!(fs::read(root.join("paths")).unwrap(), b"/pipx/tools\n");
    assert!(host.calls().ends_with("shasum -a 256 -c -\n"));

    let output = host.bootstrap().env("GITHUB_PATH", root).output().unwrap();
    assert!(!output.status.success());
    assert!(host.calls().ends_with("pipx install --force uv\n"));
    let output = host
        .bootstrap()
        .env("HOSTED_PLATFORM", "macos")
        .env("GITHUB_PATH", root)
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(
        host.calls().ends_with(
            "ln -sfn /tools/chrono-diagnostics .chrono-harness/bin/chrono-diagnostics\n"
        )
    );

    fs::remove_file(root.join("tools/jq")).unwrap();
    let absent = host.bootstrap().output().unwrap();
    assert_eq!(absent.status.code(), Some(127));
    let command_error = if cfg!(target_os = "macos") {
        ".chrono-harness/ci/bootstrap.sh: line 14: jq: command not found\n"
    } else {
        ".chrono-harness/ci/bootstrap.sh: 14: jq: not found\n"
    };
    assert_eq!(absent.stderr, command_error.as_bytes());
    assert!(host.calls().ends_with("uname -m\n"));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn installation_check_stops_on_wrong_link_and_keeps_only_selected_stdout() {
    use std::{fs, os::unix::fs::symlink};
    let host = HostedFixture::new();
    let mut cmd = host.call("check-installation-v1", "check.json");
    let denied = cmd.output().unwrap();
    assert_eq!(denied.status.code(), Some(1));
    assert!(denied.stdout.is_empty() && denied.stderr.is_empty());
    assert_eq!(host.calls(), "readlink AGENTS.md\n");
    symlink("CLAUDE.md", host.temp.path().join("AGENTS.md")).unwrap();
    let ok = cmd.output().unwrap();
    assert_eq!(ok.status.code(), Some(0));
    assert_eq!(ok.stdout, b"reminders\nverified\n");
    assert_eq!(
        host.calls(),
        "readlink AGENTS.md\nreadlink AGENTS.md\nchrono-instructions rules --host-root .\nchrono-pr pr-reminders\nchrono-ci verify --host-root . --config .chrono-harness/ci/github.json\n"
    );
    fs::remove_file(host.temp.path().join("calls")).unwrap();
    let denied = cmd
        .env("HOSTED_FAIL", "chrono-pr pr-reminders")
        .output()
        .unwrap();
    assert_eq!(denied.status.code(), Some(42));
    assert_eq!(denied.stderr, b"fixture rejected chrono-pr pr-reminders\n");
    assert!(denied.stdout.is_empty());
    assert!(host.calls().ends_with("chrono-pr pr-reminders\n"));
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn delegated_host_uses_distinct_directories_and_publishes_only_after_setup() {
    use std::fs;
    let host = HostedFixture::new();
    let root = host.temp.path();
    let mut cmd = host.call("ci-hosted-delegate-v1", ".chrono-harness/install-tools.sh");
    for _ in 0..2 {
        let output = cmd.output().unwrap();
        assert_eq!(
            output.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"mise: OK\nhost installed\n");
    }
    let paths = fs::read_to_string(root.join("paths")).unwrap();
    let lines: Vec<_> = paths.lines().collect();
    assert_eq!(lines.len(), 4);
    assert_eq!((lines[1], lines[3]), ("/tools", "/tools"));
    assert_ne!(lines[0], lines[2]);
    for entry in [lines[0], lines[2]] {
        assert!(std::path::Path::new(entry).join("mise").is_file());
    }
    let calls = host.calls();
    assert!(!calls.contains("jq ") && !calls.contains("pipx ") && !calls.contains("mise install"));
    assert!(calls.contains("mise trust\nsh .chrono-harness/install-tools.sh\nmise bin-paths"));
    let rejected = cmd
        .env("HOSTED_FAIL", "sh .chrono-harness/install-tools.sh")
        .output()
        .unwrap();
    assert_eq!(rejected.status.code(), Some(42));
    assert_eq!(
        rejected.stderr,
        b"fixture rejected sh .chrono-harness/install-tools.sh\n"
    );
    assert_eq!(fs::read_to_string(root.join("paths")).unwrap(), paths);
    let rejected = cmd
        .env(
            "HOSTED_FAIL",
            format!("mktemp -d {}/chrono-mise.XXXXXXXX", root.display()),
        )
        .output()
        .unwrap();
    assert_eq!(rejected.status.code(), Some(42));
    assert!(host.calls().ends_with(&format!(
        "mktemp -d {}/chrono-mise.XXXXXXXX\n",
        root.display()
    )));
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn registration_pipeline_needs_real_evidence_and_keeps_child_failures() {
    use chrono_host_bootstrap::verified_bindings::component_check::{
        ClosureError::*, closure_reply, metadata_input,
    };
    assert_eq!(metadata_input::<(), _>(0, 0, || panic!()), Err(Missing));
    assert_eq!(metadata_input::<(), _>(43, 0, || panic!()), Err(Exit(43)));
    assert_eq!(
        closure_reply::<(), _>(0, 0, Ok(()), 0, || panic!()),
        Err(Missing)
    );
    assert_eq!(
        closure_reply::<(), _>(21, 37, Ok(()), 0, || panic!()),
        Err(Exit(37))
    );
    assert_eq!(
        closure_reply::<(), _>(21, 0, Ok(()), 1, || None),
        Err(Exit(21))
    );
    assert_eq!(
        closure_reply(0, 0, Err("pipe"), 0, || panic!()),
        Err(Write("pipe"))
    );
    assert_eq!(
        closure_reply::<(), _>(0, 0, Ok(()), 8, || Some("invalid".into())),
        Err(Invalid("invalid".into()))
    );
    assert_eq!(closure_reply::<(), _>(0, 0, Ok(()), 8, || None), Ok(()));
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn registration_seeds_match_only_local_paths_and_preserve_missing_positions() {
    use chrono_host_bootstrap::verified_bindings::managed_check::{
        Coverage::*, local_seed, report_byte, seed_coverage,
    };
    assert_eq!(local_seed(false, None, b"/src/"), Ok(None));
    assert_eq!(
        local_seed(true, None, b"/src/"),
        Err("missing manifest path")
    );
    assert_eq!(
        local_seed(true, Some(b"/src/one"), b"/src/"),
        Ok(Some(&b"one"[..]))
    );
    assert_eq!(
        local_seed(true, Some(b"/src2/one"), b"/src/"),
        Ok(Some(&b"/src2/one"[..]))
    );
    assert_eq!(seed_coverage(0, |_| panic!()), (Empty, vec![]));
    assert_eq!(
        seed_coverage(3, |i| i != 1),
        (Missing, vec![true, false, true])
    );
    assert_eq!(seed_coverage(1, |_| true), (Complete, vec![true]));
    assert_eq!(report_byte(126), Some(126));
    assert_eq!(report_byte(127), None);
    assert_eq!(report_byte(0xd800), None);
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn phases_and_cache_links_respect_installation_and_failure_order() {
    use chrono_host_bootstrap::verified_bindings::managed_check::{
        Installer::*, Phase, PhaseStep::*, install_source, internal_phase, link_owner, phase_name,
        phase_steps,
    };
    assert!(internal_phase(2, b"--native-in-directory"));
    assert!(!internal_phase(1, b"--native-in-directory"));
    assert_eq!(phase_name(b"--native"), Some(Phase::Native));
    assert_eq!(phase_name(b"verify"), Some(Phase::Verify));
    assert_eq!(phase_name(b"build "), None);
    assert_eq!(
        phase_steps(Phase::Build),
        [Mkdir, Physical, Product, Tests, Build, Prepare]
    );
    assert_eq!(
        phase_steps(Phase::Verify),
        [Mkdir, Physical, Build, Test, Library, Sources, Receipts]
    );
    assert_eq!(
        phase_steps(Phase::Native),
        [
            Mkdir, Physical, Product, Tests, Build, Prepare, Test, Library, Sources
        ]
    );
    assert_eq!(link_owner(b"same", b"same", || panic!()), 0);
    assert_eq!(link_owner(b"old", b"new", || 33), 33);
    assert_eq!(install_source(true, true, || panic!()), Hosted);
    assert_eq!(install_source(false, true, || false), Missing);
    assert_eq!(install_source(true, false, || true), Mise);
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn native_recipe_selection_and_two_stage_candidate_failures() {
    use NativePlan::*;
    use chrono_host_bootstrap::verified_bindings::component_check::*;
    assert_eq!(
        native_plan(Some(8), Some(2), Some(true), true, true, false),
        Registration(8)
    );
    assert_eq!(
        native_plan(None::<u8>, Some(2), Some(true), true, true, false),
        Candidate(2)
    );
    assert_eq!(
        native_plan::<u8, u8>(None, None, Some(false), true, true, false),
        Dependencies(false)
    );
    assert_eq!(
        native_plan::<u8, u8>(None, None, None, false, false, true),
        Direct(true)
    );
    assert_eq!(
        native_plan::<u8, u8>(None, None, None, false, false, false),
        Direct(false)
    );
    assert_eq!(
        build_output(Some("candidate"), true),
        ("cargo.jsonl", Some("candidate"), Some("product"))
    );
    assert_eq!(build_output::<u8>(None, false), ("build.jsonl", None, None));
    assert_eq!(child_options(true, true, true, false), (false, true, false));
    assert_eq!(child_options(false, false, true, true), (true, false, true));
    assert_eq!(
        candidate_pair::<_, u8, _>(capture_result(false, 7, "bad"), |_| panic!()),
        Err(7)
    );
    assert_eq!(
        candidate_pair::<_, u8, _>(Ok("candidate"), |program| {
            assert_eq!(*program, "candidate");
            Err(45)
        }),
        Ok(("candidate", Err(45)))
    );
    assert_eq!(
        candidate_pair(Ok(4), |program| Ok(*program + 1)),
        Ok((4, Ok(5)))
    );
    assert_eq!(
        local_action(LocalStep::Install, None::<u8>),
        LocalAction::Shell
    );
    assert_eq!(
        local_action(LocalStep::Install, Some(3)),
        LocalAction::Managed(3)
    );
    assert_eq!(local_action(LocalStep::Run, Some(3)), LocalAction::Check);
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn metadata_errors_signals_and_unusable_output_stop_before_consumption() {
    use chrono_host_bootstrap::verified_bindings::component_check::*;
    assert_eq!(metadata_status(31, || panic!()), Err(31));
    assert!(!valid_packages(None, |_| panic!()));
    assert!(!valid_packages(Some(3), |i| match i {
        0 => true,
        1 => false,
        _ => panic!(),
    }));
    assert!(valid_packages(Some(2), |_| true));
    assert_eq!(selection_output(Ok((false, "unusable"))), None);
    assert_eq!(selection_output(Ok((true, "library"))), Some("library"));
    assert_eq!(before_effect(15, || panic!()), 143);
    assert_eq!(before_effect(0, || 13), 13);
    assert!(signal_if_empty(2, 2));
    assert!(!signal_if_empty(15, 2));
    assert_eq!(install_signal::<u8, u8, _>(true, || panic!()), Ok(None));
    assert_eq!(install_signal::<u8, u8, _>(false, || Err(3)), Err(3));
    assert_eq!(
        member(Some("interrupt"), true, 0),
        PipelineMember::Signal("interrupt")
    );
    assert_eq!(member(None::<u8>, false, 13), PipelineMember::Exit(13));
}
