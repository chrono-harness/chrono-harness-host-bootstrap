#![allow(unexpected_cfgs)]
//! Rust toolchain command fixture for the bootstrap binding tests.
#[cfg(not(verus_keep_ghost))]
use std::{env, path::Path, process::ExitCode};

use vstd::prelude::*;

verus! {
/// The runner fixture emits a literal wire response independently of the input rows.
fn proof_row_reply(case: &str) -> (reply: Option<&'static str>)
    ensures (match reply { Some(s) => Some(s@), None => None }) == (if case@ == "short"@ { Some("[null,false,true]"@) }
        else if case@ == "long"@ { Some("[null,false,true,null,true]"@) }
        else if case@ == "mixed"@ { Some("[null,false,false,true]"@) }
        else { None }),
{
    if case == "short" { Some("[null,false,true]") }
    else if case == "long" { Some("[null,false,true,null,true]") }
    else if case == "mixed" { Some("[null,false,false,true]") }
    else { None }
}
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let invocation = env::args().next().expect("missing fixture invocation");
    let executable = Path::new(&invocation);
    let name = executable.file_name().and_then(|value| value.to_str());
    let arguments: Vec<_> = env::args().skip(1).collect();
    let args: Vec<_> = arguments.iter().map(String::as_str).collect();

    if let Some(root) = env::var_os("CI_BATCH_MODEL") {
        use std::{fs, io::Write, os::unix::fs::symlink};
        let root = Path::new(&root);
        let data = env::var_os("MISE_DATA_DIR");
        if matches!(name, Some("uname" | "curl" | "shasum")) {
            assert!(data.is_some());
            return mock_ci_link(root, name.unwrap(), &args);
        }
        if name == Some("ln") {
            assert_eq!(args[0], "-sfn");
            fs::remove_file(args[2]).unwrap();
            symlink(args[1], args[2]).unwrap();
            return ExitCode::SUCCESS;
        }
        assert_eq!(name, Some("mise"));
        let data = data.unwrap();
        let data = Path::new(&data);
        writeln!(
            fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(root.join("calls"))
                .unwrap(),
            "{}",
            args.join(" ")
        )
        .unwrap();
        fs::write(root.join("data"), data.as_os_str().as_encoded_bytes()).unwrap();
        if env::var("FAIL_BATCH_COMMAND").as_deref() == Ok(args.join(" ").as_str()) {
            eprintln!("batch failure");
            return 23.into();
        }
        match args.as_slice() {
            ["install", ..] => {
                if Path::new("mise.toml").is_file() {
                    fs::copy("mise.toml", root.join("used-recipe")).unwrap();
                }
            }
            ["exec", "--", "rustup", "which", "cargo"] => {
                println!("{}", data.join("cargo").display())
            }
            ["which", tool] => println!("{}", data.join(tool).display()),
            _ => panic!("unknown batch command {args:?}"),
        }
        return ExitCode::SUCCESS;
    }
    if let Some(root) = env::var_os("CI_LINK_TEST") {
        return mock_ci_link(Path::new(&root), name.unwrap(), &args);
    }
    match (name, args.as_slice()) {
        (
            Some("chrono-diagnostics"),
            [
                "cli-events-v1",
                ".",
                "chrono-host-bootstrap",
                "--version",
                _,
            ],
        ) => {
            use std::io::{Read, Write};
            let mut stdout = std::io::stdout().lock();
            stdout.write_all(b"{\"ready\":true}\n").unwrap();
            stdout.flush().unwrap();
            let mut events = String::new();
            std::io::stdin().read_to_string(&mut events).unwrap();
            std::fs::write("completed", &events).unwrap();
            return ExitCode::from(1);
        }
        (
            Some("git"),
            [
                "ls-files",
                "--cached",
                "--with-tree=HEAD",
                "-z",
                "--",
                "target/native-checks",
            ],
        ) => {
            use std::io::Write;
            std::io::stdout()
                .write_all(&std::fs::read("tracked").unwrap_or_default())
                .unwrap();
        }
        (Some("fixture-compiler-query"), ["proof-rows"]) => {
            use chrono_host_bootstrap::compiler::{OutputContract, proof_rows};
            let contract = OutputContract {
                version: "fixture-version".into(),
                commit: "fixture-commit".into(),
            };
            let result = proof_rows(&contract, &["cargo λ", "proof", "proof", "ordinary"]);
            println!("{}", serde_json::to_string(&result).unwrap());
        }
        (Some("fixture-compiler-query"), [case]) => {
            let input = if case.starts_with("closed-") {
                serde_json::json!("x".repeat(8 * 1024 * 1024))
            } else {
                serde_json::json!({"source": "λ"})
            };
            let result = chrono_host_bootstrap::compiler::compiler::<bool>(input);
            println!("{}", serde_json::to_string(&result).unwrap());
        }
        (Some("chrono-harness"), ["compiler-output-v1"]) => {
            use std::io::{Read, Write};
            let case = env::var("COMPILER_FIXTURE_CASE").unwrap();
            if !case.starts_with("closed-") {
                let mut request = Vec::new();
                std::io::stdin().read_to_end(&mut request).unwrap();
                std::fs::write("request", request).unwrap();
            }
            let (status, stdout, stderr): (u8, &[u8], &[u8]) = match case.as_str() {
                "ok" | "closed-ok" => (0, b"true", b"ignored"),
                "bad-json" | "closed-bad-json" => (0, b"{", b"ignored"),
                "diagnostic" | "closed-diagnostic" => (17, b"true", "diagnostic λ\n\n".as_bytes()),
                "closed-status" | "status" => (17, b"{", b""),
                "closed-invalid-utf8" | "invalid-utf8" => (17, b"true", &[0xff]),
                "newlines" => (17, b"true", b"\n\n"),
                other => match proof_row_reply(other) {
                    Some(text) => (0, text.as_bytes(), b""),
                    None => return ExitCode::from(99),
                },
            };
            std::io::stdout().write_all(stdout).unwrap();
            std::io::stderr().write_all(stderr).unwrap();
            std::fs::write("completed", std::process::id().to_string()).unwrap();
            return ExitCode::from(status);
        }
        (Some("fixture-native"), [outcome]) => {
            let scratch = std::env::var_os("CHRONO_NATIVE_SCRATCH").expect("missing scratch");
            std::fs::write(Path::new(&scratch).join("object"), b"compiled").unwrap();
            return ExitCode::from(outcome.parse::<u8>().expect("invalid fixture exit"));
        }
        (Some("rustup"), ["which", "--toolchain", "1.95.0", tool @ ("cargo" | "rustc")]) => {
            println!("{}", executable.with_file_name(tool).display());
        }
        (Some(tool @ ("cargo" | "rustc")), ["--version"])
            if env::var("RUSTUP_TOOLCHAIN").as_deref() == Ok("1.95.0") =>
        {
            println!("{tool} 1.95.0 (fixture)");
        }
        _ => return ExitCode::from(99),
    }
    ExitCode::SUCCESS
}

#[cfg(not(verus_keep_ghost))]
fn mock_ci_link(root: &Path, program: &str, args: &[&str]) -> ExitCode {
    use std::{fs, io::Write, os::unix::fs::symlink};
    let mut log = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(root.join("calls"))
        .unwrap();
    writeln!(log, "{} {}", program, args.join(" ")).unwrap();
    let store = root.join("manager store");
    match (program, args) {
        ("uname", ["-s"]) => println!("{}", env::var("MOCK_SYSTEM").unwrap()),
        ("uname", ["-m"]) => println!("{}", env::var("MOCK_MACHINE").unwrap()),
        (
            "curl",
            [
                "--fail",
                "--silent",
                "--show-error",
                "--location",
                _,
                "--output",
                path,
            ],
        )
        | ("curl", ["-fsSL", _, "-o", path]) => {
            fs::copy(env::current_exe().unwrap(), path).unwrap();
            return env::var("MOCK_CURL_STATUS")
                .unwrap()
                .parse::<u8>()
                .unwrap()
                .into();
        }
        ("shasum", ["-a", "256", "-c", "-"]) => {
            use std::io::Read;
            let mut input = String::new();
            std::io::stdin().read_to_string(&mut input).unwrap();
            write!(log, "checksum {input}").unwrap();
            let code = env::var("MOCK_DIGEST_STATUS")
                .unwrap()
                .parse::<u8>()
                .unwrap();
            if code == 0 {
                println!("mise: OK");
            } else {
                eprintln!("checksum failure");
            }
            return code.into();
        }
        ("mkdir", ["-p", path]) => fs::create_dir_all(path).unwrap(),
        ("ln", ["-sfn", target, path]) => {
            if Path::new(path).is_symlink() {
                fs::remove_file(path).unwrap();
            }
            symlink(target, path).unwrap();
        }
        ("dirname", [path]) => println!("{}", Path::new(path).parent().unwrap().display()),
        ("mise", ["which", tool]) if *tool == "existing" || store.join(tool).exists() => {
            println!("{}\n", store.join(tool).display());
        }
        ("mise", ["which", _]) => {
            eprintln!("cache miss");
            return 1.into();
        }
        ("mise", ["install", "http:refused"]) => {
            eprintln!("install refused");
            return 23.into();
        }
        ("mise", ["install", "http:missing"]) => {
            fs::create_dir_all(&store).unwrap();
            fs::write(store.join("missing"), "").unwrap();
        }
        _ => panic!("unexpected {program} {args:?}"),
    }
    ExitCode::SUCCESS
}
