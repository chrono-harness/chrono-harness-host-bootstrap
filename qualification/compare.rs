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
    metadata: Option<Vec<u8>>,
}
fn observe(root: &Path, source: &Path, case: usize) -> Seen {
    let scratch = root.join("scratch");
    let build = scratch.join("build.jsonl");
    let meta = scratch.join("dependencies.json");
    if meta.is_file() {
        fs::remove_file(&meta).unwrap();
    }
    if meta.is_dir() {
        fs::remove_dir(&meta).unwrap();
    }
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
    let project = fs::read_to_string(root.join("project")).unwrap();
    let inner = match project.as_str() {
        "instructions" => Some(".chrono-harness/ci/native.sh"),
        "judge-workflow" => Some(".chrono-harness/native-check.sh"),
        _ => None,
    };
    if let Some(script) = inner {
        let base = source.parent().unwrap();
        let file = if base.ends_with("qualification") {
            base.join(format!("{project}-inner.sh"))
        } else {
            base.join(script)
        };
        fs::copy(file, root.join(script)).unwrap();
    }
    fs::copy(source, root.join("check.sh")).unwrap();
    fs::set_permissions(root.join("check.sh"), fs::Permissions::from_mode(0o755)).unwrap();
    for tool_name in ["chrono-host-bootstrap", "cargo", "tee", "grep", "jq"] {
        let p = root.join("bin").join(tool_name);
        if p.symlink_metadata().is_ok() {
            fs::remove_file(&p).unwrap()
        }
        if !((case == 19 || case == 21) && tool_name == "chrono-host-bootstrap"
            || case == 20 && tool_name == "cargo"
            || case == 27 && tool_name == "grep")
        {
            symlink(root.join("mock"), p).unwrap()
        }
    }
    if case == 22 {
        fs::remove_file(&tool).unwrap();
        fs::write(&tool, b"no execute").unwrap();
    }
    let direct = case >= 8 && case != 19 && case != 22;
    let mut cmd = if let (true, Some(path)) = (direct, inner) {
        let mut c = Command::new("/bin/bash");
        c.arg(path);
        c
    } else {
        Command::new("./check.sh")
    };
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
            if direct {
                if inner.is_none() {
                    cmd.arg("--native-in-directory");
                }
                if case != 8 {
                    cmd.env("CHRONO_NATIVE_SCRATCH", &scratch);
                }
                if case == 33 && inner.is_some() {
                    cmd.arg("ignored");
                }
            } else {
                cmd.arg("--native");
            }
            cmd.env("TEST_DATA", root.join("expected"))
                .env("FAIL_CASE", case.to_string())
                .env("PROJECT", &project);
            if case == 31 {
                fs::create_dir_all(&meta).unwrap();
            }
            if case == 32 {
                cmd.env("CARGO_NET_OFFLINE", "already");
            }
            let target = if case == 9 {
                cmd.env("CARGO_TARGET_DIR", "relative override");
                root.join("relative override")
            } else {
                scratch.join("cargo")
            };
            if (11..=13).contains(&case) {
                cmd.env("COMPONENT_CHECK_STOP", (case - 10).to_string());
            }
            if case == 17 {
                fs::create_dir(&build).unwrap();
            }
            if case == 18 {
                if target.is_dir() {
                    fs::remove_dir_all(&target).unwrap();
                }
            } else {
                fs::create_dir_all(target.join("debug")).unwrap();
            }
        }
    }
    let res = cmd.output().unwrap();
    let mut rows: Vec<_> = fs::read_to_string(&calls)
        .unwrap_or_default()
        .lines()
        .map(str::to_string)
        .collect();
    if let Some(n) = rows
        .windows(2)
        .position(|w| w[0].starts_with("tee ") && w[1].starts_with("cargo [\"test\""))
    {
        rows.swap(n, n + 1);
    }
    Seen {
        metadata: fs::read(&meta).ok(),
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
    let project = recipe.file_stem().unwrap().to_str().unwrap();
    fs::write(root.join("project"), project).unwrap();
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
    let mut cases: Vec<usize> = (0..=22).collect();
    if project == "judge-workflow" {
        cases.extend([32, 33]);
    } else {
        cases.extend(23..=43);
    }
    for case in cases {
        let expected = observe(&root, original, case);
        let got = observe(&root, candidate, case);
        if [2, 3, 7, 9, 10, 32, 33].contains(&case) {
            assert_eq!(expected.status.0, Some(0), "case {case} {expected:?}");
        }
        if [
            0, 1, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30,
            31, 34, 35, 36, 37, 38, 39,
        ]
        .contains(&case)
        {
            assert_ne!(expected.status.0, Some(0), "case {case} {expected:?}");
        }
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
