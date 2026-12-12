use std::{
    env,
    ffi::OsStr,
    fs,
    io::{self, Write},
    os::unix::fs::{PermissionsExt, symlink},
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

fn mocked(name: &str, args: &[String]) -> io::Result<()> {
    let root = PathBuf::from(env::var_os("FIXTURE_ROOT").unwrap());
    let mut log = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(root.join("calls"))?;
    writeln!(log, "{name} {args:?}")?;
    let last = Path::new(args.last().unwrap());
    match name {
        "uname" => println!(
            "{}",
            if args[0] == "-s" {
                if cfg!(target_os = "macos") {
                    "Darwin"
                } else {
                    "Linux"
                }
            } else if cfg!(target_os = "macos") {
                "arm64"
            } else {
                "x86_64"
            }
        ),
        "mktemp" => {
            let path = last.parent().unwrap().join("bootstrap-mise.fixed");
            fs::create_dir(&path)?;
            println!("{}", path.display());
        }
        "rm" => fs::remove_dir_all(last)?,
        "mkdir" => fs::create_dir_all(last)?,
        "ln" => symlink(&args[1], last)?,
        "dirname" => println!("{}", last.parent().unwrap().display()),
        "mise" => println!("{}", root.join("store").join(last).display()),
        _ => panic!("unexpected mock {name}"),
    }
    Ok(())
}

#[derive(Debug, PartialEq)]
struct Observation {
    status: Option<i32>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    links_directory: bool,
    links: Vec<(String, PathBuf)>,
    published: Option<Vec<u8>>,
    calls: Option<Vec<u8>>,
    stage: bool,
}

fn observe(
    root: &Path,
    case: &str,
    commands: &[&str],
    hosted: bool,
    source: &Path,
    entry: &Path,
) -> io::Result<Observation> {
    fs::create_dir(root)?;
    let work = root.join("work");
    let bin = root.join("commands");
    fs::create_dir(&work)?;
    fs::create_dir(&bin)?;
    fs::copy(source, entry)?;
    for &name in commands {
        let path = bin.join(name);
        if case.strip_prefix("denied_") == Some(name) {
            fs::write(&path, b"not executable")?;
            fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
        } else {
            symlink(env::current_exe()?, path)?;
        }
    }
    let mut command = Command::new("/bin/sh");
    command
        .arg(entry)
        .env_clear()
        .current_dir(&work)
        .env("FIXTURE_ROOT", root)
        .env("PATH", &bin)
        .env("LC_ALL", "C")
        .env("GITHUB_ACTIONS", if hosted { "true" } else { "false" });
    if !matches!(case, "missing_runner_temp" | "fixed_runner_temp_missing") {
        command.env("RUNNER_TEMP", root);
    }
    match case {
        "fixed_runner_temp_missing" => {
            command.env(
                "CHRONO_CI_HARNESS_EXECUTABLE",
                "/tmp/chrono-component.0/chrono-harness",
            );
        }
        "fixed_empty" => {
            command.env("CHRONO_CI_HARNESS_EXECUTABLE", "");
        }
        "missing_dirname" => {
            command.env("GITHUB_PATH", root.join("published"));
        }
        "github_path_dir" => {
            command.env("GITHUB_PATH", root);
        }
        "github_path_no_parent" => {
            command.env("GITHUB_PATH", root.join("no-parent/out"));
        }
        _ => {}
    }
    let output = command.output()?;
    let directory = work.join(".chrono-harness/bin");
    let mut links = Vec::new();
    if directory.is_dir() {
        for item in fs::read_dir(&directory)? {
            let item = item?;
            links.push((
                item.file_name().into_string().unwrap(),
                fs::read_link(item.path())?,
            ));
        }
        links.sort();
    }
    let result = Observation {
        status: output.status.code(),
        stdout: output.stdout,
        stderr: output.stderr,
        links_directory: directory.is_dir(),
        links,
        published: fs::read(root.join("published")).ok(),
        calls: fs::read(root.join("calls")).ok(),
        stage: root.join("bootstrap-mise.fixed").exists(),
    };
    fs::remove_dir_all(root)?;
    Ok(result)
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args().collect();
    let name = Path::new(&args[0])
        .file_name()
        .and_then(OsStr::to_str)
        .unwrap();
    if matches!(
        name,
        "uname" | "mktemp" | "rm" | "mkdir" | "ln" | "dirname" | "mise"
    ) {
        mocked(name, &args[1..]).unwrap();
        return ExitCode::SUCCESS;
    }
    let [_, original, launcher, seed, slot] = args.as_slice() else {
        panic!("original launcher seed slot")
    };
    let slot = PathBuf::from(slot);
    let entry = slot.join("ci/install.sh");
    let seeds = slot.join("ci/seeds");
    fs::create_dir_all(&seeds).unwrap();
    let suffix = if cfg!(target_os = "macos") {
        "macos-aarch64"
    } else {
        "linux-x86_64"
    };
    fs::copy(seed, seeds.join(format!("chrono-host-bootstrap-{suffix}"))).unwrap();
    let cases: &[(&str, &[&str], bool)] = &[
        ("missing_uname", &[], true),
        ("missing_mktemp", &["uname"], true),
        ("missing_curl", &["uname", "mktemp", "rm"], true),
        ("missing_runner_temp", &["uname"], true),
        ("missing_mkdir", &["mise"], false),
        ("unavailable_manager", &[], false),
        ("missing_fixed", &["mkdir", "mise"], true),
        ("missing_ln", &["mkdir", "mise"], false),
        ("missing_dirname", &["mkdir", "mise", "ln"], false),
        ("denied_ln", &["mkdir", "mise", "ln"], false),
        ("denied_mkdir", &["mise", "mkdir"], false),
        ("denied_uname", &["uname"], true),
        ("denied_mktemp", &["uname", "mktemp"], true),
        (
            "github_path_dir",
            &["mise", "mkdir", "ln", "dirname"],
            false,
        ),
        (
            "github_path_no_parent",
            &["mise", "mkdir", "ln", "dirname"],
            false,
        ),
        ("fixed_runner_temp_missing", &["mise", "mkdir"], true),
        ("fixed_empty", &["mise", "mkdir"], true),
        ("missing_cleanup", &["uname", "mktemp"], true),
    ];
    let mut failures = 0;
    for &(case, commands, hosted) in cases {
        let bucket = slot.join(case);
        let before = observe(&bucket, case, commands, hosted, Path::new(original), &entry).unwrap();
        let after = observe(&bucket, case, commands, hosted, Path::new(launcher), &entry).unwrap();
        if before != after {
            eprintln!("{case}: original {before:?}\ncandidate {after:?}");
            failures += 1;
        } else {
            println!("{case} matched, status {:?}", after.status);
        }
    }
    println!("{} of {} matched", cases.len() - failures, cases.len());
    ExitCode::from(u8::from(failures != 0))
}
