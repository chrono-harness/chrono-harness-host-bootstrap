use std::{
    env, fs,
    io::{Read, Write},
    os::unix::{
        fs::{PermissionsExt, symlink},
        process::{CommandExt, ExitStatusExt},
    },
    path::{Path, PathBuf},
    process::Command,
};

unsafe extern "C" {
    fn getpgrp() -> i32;
    fn getppid() -> i32;
    fn kill(pid: i32, sig: i32) -> i32;
}

fn mock(name: &str) {
    let argv: Vec<_> = env::args().skip(1).collect();
    let scratch = env::current_dir().unwrap().join("scratch");
    let argument = if name == "mkdir" && argv[0] != "-p" {
        assert_eq!(Path::new(&argv[0]), scratch.join("test-bin"));
        "<scratch>/test-bin"
    } else { &argv[0] };
    let mut calls = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open("calls")
        .unwrap();
    calls
        .write_all(format!("{name} {argument}\n").as_bytes())
        .unwrap();
    if name == "mktemp" {
        fs::create_dir_all(scratch.join("cargo/debug")).unwrap();
        println!("{}", scratch.display());
    }
    if name == "rm" {
        assert_eq!(argv, ["-rf", "--", scratch.to_str().unwrap()]);
        fs::remove_dir_all(&scratch).unwrap();
    }
    if name == "chrono-host-bootstrap" {
        println!("lib");
    }
    if name == "chrono-harness" { println!("bin/cargo"); }
    if name == "jq" { println!("[]"); }
    if name == "tee" {
        let mut input = Vec::new();
        std::io::stdin().read_to_end(&mut input).unwrap();
        fs::write(&argv[0], &input).unwrap();
        std::io::stdout().write_all(&input).unwrap();
    }
    let stage = if argv[0] == "check-compiler-sources" && argv[1] == "proof" {
        argv[2].rsplit('/').next().unwrap()
    } else if matches!(name, "tee" | "grep" | "rm") {
        name
    } else {
        &argv[0]
    };
    if matches!(stage, "test" | "tee") {
        fs::write(stage, std::process::id().to_string()).unwrap();
    }
    if stage == env::var("STAGE").unwrap() && !Path::new("sent").exists() {
        fs::write("sent", std::process::id().to_string()).unwrap();
        let parent = unsafe { getppid() };
        let group = unsafe { getpgrp() };
        assert!(parent > 1 && group == parent);
        let target = match env::var("SEND_TO").unwrap().as_str() {
            "group" => -group,
            "parent" => parent,
            "child" => std::process::id() as i32,
            _ => unreachable!(),
        };
        let sig = env::var("SEND_SIG").unwrap().parse().unwrap();
        assert_eq!(unsafe { kill(target, sig) }, 0);
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let name = Path::new(&args[0]).file_name().unwrap().to_str().unwrap();
    if name != "signals" {
        return mock(name);
    }
    let [_, original, candidate, recipe, seed, dir] = args.as_slice() else {
        panic!()
    };
    let dir = PathBuf::from(dir);
    fs::create_dir(&dir).unwrap();
    let dir = dir.canonicalize().unwrap();
    let mut mismatches = 0;
    let mut cases = Vec::new();
    for sig in [15, 2] {
        for target in ["parent", "group", "child"] {
            cases.push(("fmt", sig, target));
        }
    }
    for stage in ["build", "test", "check-compiler-sources", "rm"] {
        cases.push((stage, 15, "child"));
    }
    let proofs = if recipe.ends_with("judge-filemap.json") {
        &[
            "verify.filemap-graph.rlib",
            "verify.filemap-graph-tests.rlib",
        ][..]
    } else {
        &[
            "verify.release-recipe.rlib",
            "verify.release-recipe-tests.rlib",
        ][..]
    };
    for &proof in proofs {
        cases.push((proof, 15, "child"));
    }
    for (stage, sig, target) in cases {
        let mut observed = Vec::new();
        for (side, script) in [("old", original), ("new", candidate)] {
            let root = dir.join(format!("{stage}-{sig}-{target}-{side}"));
            let ci = root.join(".chrono-harness/ci");
            let bin = root.join("bin");
            fs::create_dir_all(ci.join("seeds")).unwrap();
            fs::create_dir(&bin).unwrap();
            fs::copy(script, root.join("check.sh")).unwrap();
            fs::set_permissions(root.join("check.sh"), fs::Permissions::from_mode(0o755)).unwrap();
            fs::copy(recipe, ci.join("native-check.json")).unwrap();
            let platform = if cfg!(target_os = "macos") {
                "macos-aarch64"
            } else {
                "linux-x86_64"
            };
            symlink(
                Path::new(seed).canonicalize().unwrap(),
                ci.join(format!("seeds/chrono-host-bootstrap-{platform}")),
            )
            .unwrap();
            for name in [
                "mkdir",
                "mktemp",
                "cargo",
                "chrono-harness",
                "chrono-test-git",
                "jq",
                "ln",
                "rm",
                "chrono-host-bootstrap",
                "tee",
                "grep",
            ] {
                symlink(env::current_exe().unwrap(), bin.join(name)).unwrap();
            }
            symlink("/bin/bash", bin.join("bash")).unwrap();
            symlink("/usr/bin/dirname", bin.join("dirname")).unwrap();
            let result = Command::new("./check.sh")
                .arg("--native")
                .current_dir(&root)
                .process_group(0)
                .env_clear()
                .env("PATH", &bin)
                .env("CARGO_TARGET_DIR", root.join("scratch/cargo"))
                .env("SEND_SIG", sig.to_string())
                .env("STAGE", stage)
                .env("SEND_TO", target)
                .output()
                .unwrap();
            assert!(root.join("sent").exists(), "{:?}", result);
            let calls = fs::read_to_string(root.join("calls"))
                .unwrap()
                .replace("tee log\ncargo test\n", "cargo test\ntee log\n");
            let stderr = String::from_utf8(result.stderr).unwrap();
            let removed = !root.join("scratch").exists();
            println!(
                "{stage} {sig} {target} {side} exit={:?} signal={:?} removed={} calls={:?} stdout={:?} stderr={:?}",
                result.status.code(),
                result.status.signal(),
                removed,
                calls,
                String::from_utf8_lossy(&result.stdout),
                stderr
            );
            let mut normalized = stderr;
            for key in ["tee", "test", "sent"] {
                if let Ok(pid) = fs::read_to_string(root.join(key)) {
                    normalized =
                        normalized.replace(&format!(" {pid:>5} "), &format!(" <{key}-pid> "));
                }
            }
            observed.push((result.status, removed, calls, result.stdout, normalized));
        }
        if observed[0] != observed[1] {
            eprintln!("stage={stage} signal={sig} target={target} differs");
            mismatches += 1;
        }
    }
    assert_eq!(mismatches, 0);
}
