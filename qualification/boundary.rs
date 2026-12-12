use std::{
    env, fs,
    io::{self, Read, Write},
    os::unix::fs::symlink,
    path::Path,
    process,
};
fn input() -> String {
    let mut v = String::new();
    io::stdin().read_to_string(&mut v).unwrap();
    v
}
fn record(what: &str) {
    let mut f = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open("calls")
        .unwrap();
    f.write_all(format!("{what}\n").as_bytes()).unwrap();
}
pub fn mock(program: &str, args: &[String]) {
    let strings = args.iter().map(|s| s.as_str()).collect::<Vec<_>>();
    let a = strings.as_slice();
    let host = env::var("HOST").unwrap();
    let case = env::var("CASE").unwrap();
    let here = env::current_dir().unwrap();
    let first = a.first().copied().unwrap_or("");
    let key = match (program, a) {
        ("cargo", ["test", "--no-run", ..]) => "no-run",
        ("cargo", ["fmt", ..]) if a.last().unwrap().contains("fixture") => "fixture-fmt",
        ("cargo", ["fmt", ..]) if a.last().unwrap().contains("-tests") => "test-fmt",
        ("cargo", _) => first,
        ("jq", ["--arg", ..]) => "map",
        ("jq", ["-e", ..]) => "coverage",
        ("jq", ["-cn", ..]) => "runner",
        ("jq", ["-er", ..]) => "declaration",
        ("chrono-harness", ["compiler-output-v1", ..]) => "select-bin",
        ("chrono-host-bootstrap" | "selected", ["run-compiler-proof", _, op, ..]) => op,
        ("chrono-host-bootstrap" | "selected", ["collect-compiler-proof", _, op, ..]) => {
            &format!("collect-{op}")
        }
        ("chrono-host-bootstrap" | "selected", _) => first,
        ("ln", _) if a.last().unwrap().ends_with("chrono-diagnostics") => "link-second",
        ("ln", _)
            if a.last().unwrap().ends_with("chrono-harness") && host == "judge-registration" =>
        {
            "link-runner"
        }
        _ => program,
    };
    if program == "dirname" {
        println!(".");
        return;
    }
    let stdin = if matches!(
        key,
        "map" | "coverage" | "select-bin" | "chrono-judge-filemap" | "tee" | "python3"
    ) {
        input()
    } else {
        String::new()
    };
    let vars = [
        "TMPDIR",
        "CARGO_TARGET_DIR",
        "PATH",
        "VERUS",
        "CHRONO_CHECK_SOURCE",
        "CHRONO_TEST_REGISTRATION",
        "CHRONO_TEST_GIT",
    ]
    .map(env::var_os);
    record(&format!("{key} {program} {a:?} {vars:?} stdin={stdin:?}"));
    if key == case {
        eprintln!("injected {key}");
        process::exit(37)
    }
    match (program, a) {
        ("mkdir", ["-p", target]) => fs::create_dir_all(target).unwrap(),
        ("mkdir", [target]) => fs::create_dir(target).unwrap(),
        ("ln", ["-s", src, dst]) => {
            if symlink(src, dst).is_err() {
                eprintln!("fixture: link already exists");
                process::exit(1)
            }
        }
        ("readlink", [path]) => match fs::read_link(path) {
            Ok(v) => println!("{}", v.display()),
            Err(_) => process::exit(1),
        },
        ("cargo", ["build", ..]) => {
            let d = Path::new(&env::var("CARGO_TARGET_DIR").unwrap()).join("debug");
            fs::create_dir_all(&d).unwrap();
            println!("build event")
        }
        ("cargo", ["metadata", ..]) => println!(
            "{{\"packages\":[{{\"source\":null,\"manifest_path\":\"{}/fixture/Cargo.toml\"}}]}}",
            here.display()
        ),
        ("cargo", ["test", "--locked", ..]) if host == "judge-registration" => {
            for (k, line) in include_str!("registration-expected.txt")
                .lines()
                .enumerate()
            {
                if case != format!("omit{k}") {
                    println!("{line}")
                }
            }
        }
        ("cargo", _) => {}
        ("tee", [p]) => {
            fs::write(p, &stdin).unwrap();
            print!("{stdin}")
        }
        ("grep", ["-Fxq", pattern, p]) => {
            if !fs::read_to_string(p)
                .unwrap()
                .lines()
                .any(|s| s == *pattern)
            {
                process::exit(1)
            }
        }
        ("jq", ["--arg", ..]) => {
            if !stdin.is_empty() {
                print!("{}", include_str!("closure-request.json"))
            }
        }
        ("jq", ["-e", ..]) => {
            if !stdin.is_empty() {
                println!("true")
            }
        }
        ("jq", ["-cn", "--arg", "path", p, ..]) => println!("[\"/usr/bin/env\",\"{p}\"]"),
        ("jq", ["-er", ..]) => print!("{}", include_str!("bootstrap-args.txt")),
        ("chrono-judge-filemap", ["closure-v1"]) => {
            if !stdin.is_empty() {
                print!("{}", include_str!("closure.json"))
            }
        }
        ("chrono-harness", ["compiler-output-v1", ..]) => {
            assert_eq!(stdin, "build event\n");
            println!("{}/bin/selected", here.display())
        }
        ("chrono-host-bootstrap" | "selected", ["select-native-cargo-library", ..]) => {
            println!("lib with spaces")
        }
        ("chrono-host-bootstrap" | "selected", ["collect-compiler-proof", ..]) => {
            print!("{}", include_str!("proof.json"))
        }
        ("python3", ["-c", _]) => {
            if stdin == include_str!("proof.json") {
                print!("{}", include_str!("projected.json"))
            } else {
                process::exit(1)
            }
        }
        ("chrono-host-bootstrap" | "selected" | "mise" | "chrono-harness", _) => {}
        _ => panic!("unmatched mock {program} {args:?}"),
    }
}
