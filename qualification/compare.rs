use std::{
    env, fs,
    os::unix::fs::{PermissionsExt, symlink},
    os::unix::process::ExitStatusExt,
    path::{Path, PathBuf},
    process::Command,
};
#[derive(Debug, PartialEq)]
struct Seen {
    status: (Option<i32>, Option<i32>),
    out: Vec<u8>,
    err: Vec<u8>,
    calls: Vec<String>,
    log: Option<Vec<u8>>,
    build: Option<Vec<u8>>,
}
fn observe(root: &Path, source: &Path, case: usize) -> Seen {
    let scratch = root.join("scratch");
    let build = scratch.join("build.jsonl");
    let calls = root.join("calls");
    fs::create_dir_all(&scratch).unwrap();
    if build.is_dir() {
        fs::remove_dir(&build).unwrap()
    } else if build.is_file() {
        fs::remove_file(&build).unwrap()
    }
    if calls.exists() {
        fs::remove_file(&calls).unwrap()
    }
    let log = scratch.join("tests.log");
    if log.is_file() {
        fs::remove_file(&log).unwrap();
    }
    let ci = root.join(".chrono-harness/ci/install.sh");
    let tool = root.join(".chrono-harness/bin/chrono-harness");
    for p in [&ci, &tool] {
        if p.symlink_metadata().is_ok() {
            fs::remove_file(p).unwrap()
        }
    }
    if case != 4 {
        fs::write(&ci, b"").unwrap()
    }
    if case != 5 {
        symlink(root.join("mock"), &tool).unwrap()
    }
    fs::copy(source, root.join("check.sh")).unwrap();
    fs::set_permissions(root.join("check.sh"), fs::Permissions::from_mode(0o755)).unwrap();
    for tool_name in [
        "chrono-host-bootstrap",
        "cargo",
        "tee",
        "grep",
        "mkdir",
        "mktemp",
        "chrono-harness",
        "chrono-test-git",
        "jq",
        "ln",
        "rm",
    ] {
        let p = root.join("bin").join(tool_name);
        if p.symlink_metadata().is_ok() {
            fs::remove_file(&p).unwrap()
        }
        if !((case == 19 || case == 21) && tool_name == "chrono-host-bootstrap"
            || case == 20 && tool_name == "cargo"
            || case == 27 && tool_name == "grep"
            || case == 28 && tool_name == "mkdir"
            || case == 29 && tool_name == "mktemp"
            || case == 30 && tool_name == "rm"
            || case == 38 && tool_name == "chrono-harness"
            || case == 39 && tool_name == "chrono-test-git"
            || case == 40 && tool_name == "jq"
            || case == 41 && tool_name == "ln")
        {
            symlink(root.join("mock"), p).unwrap()
        }
    }
    if case == 22 {
        fs::remove_file(&tool).unwrap();
        fs::write(&tool, b"no execute").unwrap();
    }
    let mut cmd = Command::new("./check.sh");
    cmd.current_dir(root)
        .env_clear()
        .env("PATH", root.join("bin"))
        .env("COMPONENT_CHECK_CALLS", &calls);
    match case {
        0 => {
            cmd.arg("--bad");
        }
        1 => {
            cmd.args(["--native", "extra"]);
        }
        2..=5 | 22 => {
            if case == 3 {
                cmd.env("CHRONO_CHECK_SOURCE", "adhoc");
            }
        }
        6 => {
            cmd.arg("--native-in-directory");
        }
        _ => {
            cmd.arg("--native")
                .env("TEST_DATA", root.join("expected"))
                .env("FAIL_CASE", case.to_string())
                .env("SAMPLE", &scratch);
            let target = if case == 9 {
                cmd.env("CARGO_TARGET_DIR", "relative override");
                root.join("relative override")
            } else {
                scratch.join("cargo")
            };
            if (11..=13).contains(&case) {
                cmd.env("COMPONENT_CHECK_STOP", (case - 8).to_string());
            }
            if case == 17 {
                fs::create_dir(&build).unwrap();
            }
            if case == 18 {
                if target.join("debug").is_dir() {
                    fs::remove_dir(target.join("debug")).unwrap();
                }
            } else {
                fs::create_dir_all(target.join("debug")).unwrap();
            }
        }
    }
    if source.parent().unwrap().ends_with("qualification") {
        cmd.env("EXPECT_NATIVE_RECIPE","1");
    }
    let res = cmd.output().unwrap();
    let mut rows: Vec<_> = fs::read_to_string(&calls)
        .unwrap_or_default()
        .lines()
        .map(str::to_string)
        .collect();
    if rows.len() >= 7 && rows[5].starts_with("tee ") && rows[6].starts_with("cargo [\"test\"") {
        rows.swap(5, 6);
    }
    Seen {
        status: (res.status.code(), res.status.signal()),
        out: res.stdout,
        err: res.stderr,
        calls: rows,
        log: fs::read(&log).ok(),
        build: fs::read(&build).ok(),
    }
}
fn main() {
    let a: Vec<_> = env::args_os().skip(1).map(PathBuf::from).collect();
    assert_eq!(a.len(), 6);
    let [original, candidate, owner, fixture, recipe, root] = a.as_slice() else {
        unreachable!()
    };
    assert!(!root.exists());
    fs::create_dir_all(root).unwrap();
    let root = root.canonicalize().unwrap();
    fs::create_dir_all(root.join(".chrono-harness/ci/seeds")).unwrap();
    fs::create_dir_all(root.join(".chrono-harness/bin")).unwrap();
    fs::create_dir(root.join("bin")).unwrap();
    if recipe.with_extension("expected").exists() {
        fs::copy(recipe.with_extension("expected"), root.join("expected")).unwrap();
    } else {
        fs::write(root.join("expected"), "test native ... ok\n").unwrap();
    }
    fs::copy(recipe, root.join(".chrono-harness/ci/native-check.json")).unwrap();
    let asset = if cfg!(target_os = "macos") {
        "chrono-host-bootstrap-macos-aarch64"
    } else {
        "chrono-host-bootstrap-linux-x86_64"
    };
    symlink(
        owner.canonicalize().unwrap(),
        root.join(".chrono-harness/ci/seeds").join(asset),
    )
    .unwrap();
    symlink(fixture.canonicalize().unwrap(), root.join("mock")).unwrap();
    for k in ["cargo", "chrono-host-bootstrap"] {
        symlink(root.join("mock"), root.join("bin").join(k)).unwrap();
    }
    for (n, t) in [("bash", "/bin/bash"), ("dirname", "/usr/bin/dirname")] {
        symlink(t, root.join("bin").join(n)).unwrap();
    }
    let mut failed = 0;
    let map = recipe.ends_with("judge-filemap.json");
    for case in (0..38).chain(if map {39..45} else {38..39}).chain(if map {45..45} else {45..48}) {
        let expected = observe(&root, original, case);
        let got = observe(&root, candidate, case);
        if (34..38).contains(&case) {
            let proof = (case - 34) / 2;
            let exit = expected.status.0.unwrap();
            if map {
                assert_eq!(exit,1);
            } else if case % 2 == 0 {
                assert_ne!(exit, 0);
            } else {
                assert_eq!(exit, 40 + proof as i32);
            }
            assert!(expected.calls.last().unwrap().starts_with("rm "));
            println!(
                "proof {proof} exit={exit} error={:?}",
                String::from_utf8_lossy(&expected.err)
            );
        }
        if case >= 38 { assert_ne!(expected.status.0,Some(0)); }
        if got != expected {
            failed += 1;
            eprintln!("old {expected:?}\nnew {got:?}");
            eprintln!(
                "case {case}\nold status={:?} stderr={}\nnew status={:?} stderr={}\nstdout match {} calls match {} build match {}",
                expected.status,
                String::from_utf8_lossy(&expected.err),
                got.status,
                String::from_utf8_lossy(&got.err),
                expected.out == got.out,
                expected.calls == got.calls,
                expected.build == got.build
            );
        } else {
            println!("case {case} stdout/stderr, exit, calls, test log and build match");
        }
    }
    assert_eq!(failed, 0);
}
