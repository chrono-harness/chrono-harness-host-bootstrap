mod boundary;
use std::{
    env, fs,
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::Command,
};
const IN: &str = "--native-in-directory";
fn run(root: &Path, host: &str, phase: &str, case: &str, want: i32) {
    if env::var_os("RUST_BOOTSTRAP").is_some()
        && matches!(
            case,
            "map" | "coverage" | "runner" | "declaration" | "python3"
        )
    {
        eprintln!("{host} {phase} {case} old helper failure injection only");
        return;
    }
    let dir = root.join(format!("{host}.{phase}.{case}"));
    fs::create_dir(&dir).unwrap();
    let bin = dir.join("bin");
    let scratch = dir.join("work dir");
    let harness = dir.join(".chrono-harness");
    for d in [&bin, &scratch, &harness.join("ci"), &harness.join("bin")] {
        fs::create_dir_all(d).unwrap()
    }
    if let Some(candidate) = env::var_os("RUST_BOOTSTRAP") {
        fs::copy("candidate.sh", dir.join("check.sh")).unwrap();
        fs::copy(format!("{host}.json"), harness.join("ci/native-check.json")).unwrap();
        fs::create_dir(harness.join("ci/seeds")).unwrap();
        symlink(
            candidate,
            harness.join(if cfg!(target_os = "macos") {
                "ci/seeds/chrono-host-bootstrap-macos-aarch64"
            } else {
                "ci/seeds/chrono-host-bootstrap-linux-x86_64"
            }),
        )
        .unwrap();
    } else {
        fs::copy(format!("{host}.sh"), dir.join("check.sh")).unwrap();
    }
    fs::copy("units.json", harness.join("ci/units.json")).unwrap();
    fs::copy("filemap.json", harness.join("FILEMAP.json")).unwrap();
    let exe = env::current_exe().unwrap();
    for n in [
        "dirname",
        "cargo",
        "mise",
        "chrono-host-bootstrap",
        "chrono-judge-filemap",
        "jq",
        "tee",
        "grep",
        "python3",
        "selected",
        "chrono-harness",
        "ln",
        "mkdir",
        "readlink",
        "chrono-test-git",
    ] {
        if (case == "no-git" && n == "chrono-test-git")
            || (case == "no-mise" && n == "mise")
            || (case == "no-candidate" && n == "selected")
        {
            continue;
        }
        symlink(&exe, bin.join(n)).unwrap();
    }
    symlink(&exe, harness.join("bin/chrono-harness")).unwrap();
    let target = dir.join("physical dir");
    let debug = target.join("debug");
    fs::create_dir_all(&debug).unwrap();
    symlink(&target, dir.join("target")).unwrap();
    if case == "existing" || case == "wrong" {
        symlink(
            if case == "existing" {
                "chrono-cache-mock-owner"
            } else {
                "stale"
            },
            debug.join("chrono-harness"),
        )
        .unwrap();
    }
    let cmd = &mut Command::new("/bin/bash");
    cmd.current_dir(&dir)
        .env_clear()
        .env("LC_ALL", "C")
        .env("HOST", host)
        .env("CASE", case)
        .env("PATH", &bin)
        .arg("./check.sh");
    if case != "no-target" {
        cmd.env("CARGO_TARGET_DIR", "target");
    }
    if case != "no-scratch" {
        cmd.env("CHRONO_NATIVE_SCRATCH", &scratch);
    }
    if case == "hosted" {
        cmd.env("GITHUB_ACTIONS", "true").env(
            "CHRONO_CI_HOST_BOOTSTRAP_EXECUTABLE",
            bin.join("chrono-host-bootstrap"),
        );
    }
    if case == "override" {
        cmd.env("VERUS", "custom verifier");
    }
    match phase {
        "local" => (),
        "invalid" => {
            cmd.arg("?");
        }
        "public" => {
            cmd.arg("--native");
        }
        "split" => {
            cmd.arg("build");
        }
        "extra" => {
            cmd.args(["verify", "extra"]);
        }
        "internal" => {
            cmd.arg(IN);
        }
        _ => {
            cmd.args([IN, phase]);
        }
    }
    let out = cmd.output().unwrap();
    fs::write(dir.join("stdout"), &out.stdout).unwrap();
    fs::write(dir.join("stderr"), &out.stderr).unwrap();
    let calls = fs::read_to_string(dir.join("calls")).unwrap_or_default();
    let keys: Vec<_> = calls
        .lines()
        .map(|s| s.split_once(' ').unwrap().0)
        .collect();
    assert_eq!(
        out.status.code(),
        Some(want),
        "{host} {phase} {case} {keys:?} {}",
        String::from_utf8_lossy(&out.stderr)
    );
    if want == 0 && case == "ok" {
        if phase == "build" {
            assert_eq!(
                keys,
                [
                    "mkdir",
                    "fmt",
                    "test-fmt",
                    "build",
                    "no-run",
                    "readlink",
                    "ln",
                    "readlink",
                    "link-second"
                ]
            )
        }
        if phase == "--native" {
            assert_eq!(
                &keys[9..],
                [
                    "test",
                    "select-native-cargo-library",
                    "check-compiler-sources"
                ]
            )
        }
        if phase == "verify" {
            assert_eq!(
                keys,
                [
                    "mkdir",
                    "build",
                    "test",
                    "select-native-cargo-library",
                    "check-compiler-sources",
                    "verify.cache-planner",
                    "verify.cache-planner-tests",
                    "collect-verify.cache-planner",
                    "collect-verify.cache-planner-tests"
                ]
            )
        }
        if phase == "internal" && host == "judge-registration" {
            assert_eq!(keys.iter().filter(|x| **x == "grep").count(), 7);
            assert!(calls.contains("target/debug/chrono-judge-registration"));
            assert_eq!(
                fs::read_link(scratch.join("test-bin/chrono-harness")).unwrap(),
                Path::new("target/debug/chrono-harness-test-cli")
            )
        }
        if phase == "internal" && host == "host-bootstrap" {
            assert_eq!(
                String::from_utf8(out.stdout.clone()).unwrap(),
                include_str!("projected.json").repeat(3)
            );
            assert_eq!(
                calls.lines().filter(|l| l.contains(" selected ")).count(),
                8
            )
        }
    }
    if case == "link-second" {
        assert!(debug.join("chrono-harness").is_symlink());
        assert!(!debug.join("chrono-diagnostics").is_symlink())
    }
    if case == "wrong" {
        assert_eq!(
            fs::read_link(debug.join("chrono-harness")).unwrap(),
            Path::new("stale")
        )
    }
    if case.starts_with("omit") {
        assert!(!keys.contains(&"select-native-cargo-library"));
        assert!(String::from_utf8_lossy(&out.stderr)
            .contains("required registration consumer did not pass"))
    }
    if case == "override" {
        assert!(calls.contains("custom verifier"))
    }
    if case == "no-candidate" {
        assert!(!keys.contains(&"check-compiler-sources"))
    }
    println!("{host} {phase} {case} exit={want} calls={}", keys.len())
}
fn main() {
    let a: Vec<String> = env::args().collect();
    let name = Path::new(&a[0]).file_name().unwrap().to_str().unwrap();
    if name != "replay" {
        return boundary::mock(name, &a[1..]);
    }
    let root = PathBuf::from(&a[1]);
    fs::create_dir(&root).unwrap();
    let root = root.canonicalize().unwrap();
    for host in ["cache", "judge-registration", "host-bootstrap"] {
        if env::var("ONLY").is_ok_and(|v| v != host) {
            continue;
        }
        let probe = |phase: &str, case: &str, want| run(&root, host, phase, case, want);
        probe("invalid", "ok", 2);
        probe("public", "ok", 0);
        let base = if host == "cache" {
            "--native"
        } else {
            "internal"
        };
        for (case, exit) in [
            ("ok", 0),
            ("no-target", 0),
            ("no-scratch", 1),
            ("fmt", 37),
            ("test-fmt", 37),
            ("build", 37),
            ("test", 37),
            (
                "select-native-cargo-library",
                if host == "host-bootstrap" { 37 } else { 1 },
            ),
            (
                "check-compiler-sources",
                if host == "host-bootstrap" { 37 } else { 1 },
            ),
        ] {
            probe(base, case, exit)
        }
        match host {
            "cache" => {
                for (phase, case, exit) in [
                    ("internal", "ok", 2),
                    ("split", "no-target", 2),
                    ("split", "ok", 0),
                    ("extra", "ok", 2),
                    ("build", "ok", 0),
                    ("verify", "ok", 0),
                    ("verify", "override", 0),
                    ("build", "existing", 0),
                    ("build", "wrong", 1),
                    ("build", "no-run", 37),
                    ("build", "link-second", 37),
                    ("build", "mkdir", 37),
                    ("verify", "verify.cache-planner", 1),
                    ("verify", "verify.cache-planner-tests", 1),
                    ("verify", "collect-verify.cache-planner", 1),
                    ("verify", "collect-verify.cache-planner-tests", 1),
                ] {
                    probe(phase, case, exit)
                }
            }
            "judge-registration" => {
                for c in [
                    "fixture-fmt",
                    "metadata",
                    "map",
                    "coverage",
                    "chrono-judge-filemap",
                    "mkdir",
                    "link-runner",
                    "runner",
                    "tee",
                ] {
                    probe(base, c, 37)
                }
                for n in 0..7 {
                    probe(base, &format!("omit{n}"), 1)
                }
                probe(base, "no-git", 1);
            }
            _ => {
                for (case, want) in [
                    ("ok", 0),
                    ("hosted", 0),
                    ("no-mise", 1),
                    ("mise", 37),
                    ("declaration", 37),
                ] {
                    probe("local", case, want)
                }
                probe(base, "override", 0);
                probe(base, "select-bin", 37);
                probe(base, "no-candidate", 127);
                probe(base, "python3", 1);
                for operation in [
                    "verify.bootstrap-bindings",
                    "verify.bootstrap-bindings-tests",
                    "verify.bootstrap-cargo-tests",
                ] {
                    probe(base, operation, 37);
                    probe(base, &format!("collect-{operation}"), 1)
                }
            }
        }
    }
}
