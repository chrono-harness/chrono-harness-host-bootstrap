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
        "CHRONO_TEST_MIXED",
        "CHRONO_TEST_ROUTES",
        "CHRONO_TEST_CI",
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
    calls
        .write_all(format!("{name} {argv:?} {vars:?}\n").as_bytes())
        .unwrap();
    if Some(index)
        == env::var("COMPONENT_CHECK_STOP")
            .ok()
            .and_then(|s| s.parse().ok())
    {
        return 37.into();
    }
    let case: usize = env::var("FAIL_CASE")
        .unwrap_or_default()
        .parse()
        .unwrap_or_default();
    match (name, first) {
        ("mkdir", _) if case == 7 => return 7.into(),
        ("mktemp", _) if case == 8 => return 8.into(),
        ("mktemp", _) => println!("{}", env::var("SAMPLE").unwrap()),
        ("rm", _) if matches!(case, 31 | 32) => return 29.into(),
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
            if matches!(case, 14 | 25 | 32) {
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
            if matches!(case, 15 | 33) {
                return 31.into();
            }
            println!("lib with spaces");
        }
        ("chrono-host-bootstrap", "check-compiler-sources") if case == 16 => return 32.into(),
        ("chrono-host-bootstrap", "check-compiler-sources") if case >= 34 => {
            // The native check is call eight. Remove this mock just before
            // a selected proof, or return a distinct failure on that proof.
            let proof = (case - 34) / 2;
            if case % 2 == 0 && index == 8 + proof {
                fs::remove_file("bin/chrono-host-bootstrap").unwrap();
            }
            if case % 2 != 0 && index == 9 + proof {
                return (40 + proof as u8).into();
            }
        }
        _ => (),
    }
    ExitCode::SUCCESS
}
