use std::{
    env, fs,
    io::{self, Read, Write},
    path::Path,
    process::ExitCode,
};

fn main() -> ExitCode {
    let args: Vec<_> = env::args().collect();
    let name = Path::new(&args[0]).file_name().unwrap().to_str().unwrap();
    let argv = &args[1..];
    let first = argv.first().map(String::as_str).unwrap_or("");
    let vars = [
        "CHRONO_WORKFLOW_TEST_CLI",
        "CARGO_NET_OFFLINE",
        "PATH",
        "TMPDIR",
        "CARGO_TARGET_DIR",
        "CHRONO_CHECK_SOURCE",
    ]
    .map(env::var_os);
    let path = env::var_os("COMPONENT_CHECK_CALLS").unwrap();
    let index = fs::read_to_string(&path)
        .unwrap_or_default()
        .lines()
        .count()
        + 1;
    let mut calls = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(path)
        .unwrap();
    let case = env::var("FAIL_CASE")
        .unwrap_or_default()
        .parse::<usize>()
        .unwrap_or_default();
    let project = env::var("PROJECT").unwrap_or_default();
    let observed = argv;
    if name == "jq" {
        let text = fs::read_to_string(argv.last().unwrap()).unwrap();
        let bad = matches!(case, 28 | 29 | 30 | 36..=39) || case == 40 && project == "instructions";
        assert!(text.contains("packages"));
        assert_eq!(first, "-e");
        return u8::from(bad).into();
    }
    calls
        .write_all(format!("{name} {observed:?} {vars:?}\n").as_bytes())
        .unwrap();
    if Some(index)
        == env::var("COMPONENT_CHECK_STOP")
            .ok()
            .and_then(|s| s.parse().ok())
    {
        return 37.into();
    }
    match (name, first) {
        ("cargo", "metadata") => {
            let test = argv[4].contains("-tests");
            let root = env::current_dir().unwrap();
            let p = root.join(format!("crates/{project}/Cargo.toml"));
            let t = root.join(format!("crates/{project}-tests/Cargo.toml"));
            if (case == 34 && test) || (case == 35 && !test) {
                return 35.into();
            }
            let source = match case {
                28 => "git+ssh://GITHUB.COM:Chrono-Harness/repo",
                29 => "git+https://github.com/ChronoAIProject/chrono-harness.git",
                30 => "object+unknown",
                36 => "git+https://github.com/ChronoAIProject/chrono-harness#tip",
                37 => "git+https://github.com/ChronoAIProject/chrono-harness?rev=main",
                38 => "git+https://github.com/ChronoAIProject/chrono-harness",
                39 => "git+https://github.com/ChronoAIProject/chrono-harness/tree",
                41 => "git+https://github.com/ChronoAIProject/chrono-harness-private",
                42 => "git+https://github.com/chrono-harnessX/repo",
                43 => "git+https://github.com/chrono-harness",
                _ => "registry+https://example.test",
            };
            let local = if test || case == 40 { t } else { p };
            println!(
                "{{\"packages\":[{{\"source\":null,\"manifest_path\":{local:?}}},{{\"source\":{source:?}}}]}}"
            );
        }
        ("cargo", "run") => {
            assert_eq!(argv[7], "--example");
            assert_eq!(argv[8], "required_consumers");
            let text = fs::read_to_string(&argv[10]).unwrap();
            if case == 24 {
                return 24.into();
            }
            for n in &argv[11..] {
                if !text.lines().any(|s| s == format!("test {n} ... ok")) {
                    return 18.into();
                }
            }
        }
        ("cargo", "build") => println!("event"),
        ("cargo", "test") => {
            let tests = fs::read_to_string(env::var_os("TEST_DATA").unwrap()).unwrap();
            for (i, line) in tests.lines().enumerate() {
                if case == 26 && i == 1 {
                    println!("{line} ignored");
                } else {
                    println!("{line}");
                }
            }
            if matches!(case, 14 | 25) {
                return 17.into();
            }
        }
        ("tee", _) => {
            let mut bytes = Vec::new();
            io::stdin().read_to_end(&mut bytes).unwrap();
            fs::write(first, &bytes).unwrap();
            io::stdout().write_all(&bytes).unwrap();
            if matches!(case, 23 | 25) {
                return 23.into();
            }
        }
        ("grep", "-Fxq") => {
            let log = fs::read_to_string(&argv[2]).unwrap();
            if case == 24 {
                return 2.into();
            }
            if !log.lines().any(|line| line == argv[1]) {
                return 1.into();
            }
        }
        ("chrono-host-bootstrap", "select-native-cargo-library") => {
            if case == 15 {
                return 31.into();
            }
            println!("lib with spaces");
        }
        ("chrono-host-bootstrap", "check-compiler-sources") if case == 16 => return 32.into(),
        _ => (),
    }
    ExitCode::SUCCESS
}
