use std::{
    collections::BTreeMap,
    env,
    fs::{self, OpenOptions},
    io::{self, Read, Write},
    os::unix::fs::{symlink, PermissionsExt},
    path::{Path, PathBuf},
    process::{self, Command},
};
const ENTRY: &str = ".chrono-harness/ci/install.sh";
const NAMES: &[&str] = &[
    "mise", "mktemp", "sed", "uname", "curl", "shasum", "chmod", "mkdir", "ln", "dirname", "rm",
];
fn trace(cmd: &str, args: &[String]) {
    let mut f = OpenOptions::new()
        .create(true)
        .append(true)
        .open(env::var_os("CH_TEST_TRACE").unwrap())
        .unwrap();
    writeln!(
        f,
        "{} {:?} trust={:?}",
        cmd,
        args,
        env::var_os("MISE_TRUSTED_CONFIG_PATHS")
    )
    .unwrap();
}
fn mock(name: &str, args: &[String]) {
    trace(name, args);
    let ops: Vec<_> = args.iter().map(String::as_str).collect();
    let fail = env::var("CH_TEST_FAIL").unwrap();
    if fail == name || fail == format!("{}:{}", name, args.last().map(String::as_str).unwrap_or(""))
    {
        eprintln!("fixture refused {name}");
        process::exit(17)
    }
    match (name, &ops[..]) {
        ("uname", ["-s"]) => println!(
            "{}",
            if cfg!(target_os = "macos") {
                "Darwin"
            } else {
                "Linux"
            }
        ),
        ("uname", ["-m"]) => println!(
            "{}",
            if fail == "arch" {
                "unknown"
            } else if cfg!(target_os = "macos") {
                "arm64"
            } else {
                "x86_64"
            }
        ),
        ("mktemp", ["-d", arg]) => {
            let p = arg.replace("XXXXXXXX", "one12345");
            fs::create_dir(&p).unwrap();
            println!("{p}")
        }
        ("sed", [expr, src]) => {
            assert_eq!(
                expr,
                &r#"s|url = "\(https://github\.com/[^?" ]*\)\(\?[^"]*\)\{0,1\}"|url = "\1?request=diagnostics-mise.one12345"|"#
            );
            let data = fs::read_to_string(src).unwrap();
            assert_eq!(data, env::var("CH_TEST_INPUT").unwrap());
            println!("url = \"https://github.com/tool?request=diagnostics-mise.one12345\"");
        }
        ("curl", _) => {
            fs::copy(env::current_exe().unwrap(), args.last().unwrap()).unwrap();
        }
        ("shasum", _) => {
            let mut b = vec![];
            io::stdin().read_to_end(&mut b).unwrap();
            let mut f = OpenOptions::new()
                .append(true)
                .open(env::var_os("CH_TEST_TRACE").unwrap())
                .unwrap();
            writeln!(f, "stdin {:?}", b).unwrap();
            println!("mise: OK")
        }
        ("chmod", ["700", p]) => fs::set_permissions(p, fs::Permissions::from_mode(0o700)).unwrap(),
        ("mkdir", ["-p", p]) => fs::create_dir_all(p).unwrap(),
        ("rm", ["-rf", "--", p]) => fs::remove_dir_all(p).unwrap(),
        ("ln", ["-sfn", src, dst]) => {
            let _ = fs::remove_file(dst);
            symlink(src, dst).unwrap()
        }
        ("dirname", [p]) => println!("{}", Path::new(p).parent().unwrap().display()),
        ("mise", ["-C", stage, mode, tool]) => {
            assert_eq!(
                fs::read_to_string(Path::new(stage).join("mise.toml")).unwrap(),
                "url = \"https://github.com/tool?request=diagnostics-mise.one12345\"\n"
            );
            if *mode == "install" {
                if fail == "install" {
                    process::exit(23)
                };
                return;
            }
            assert_eq!(*mode, "which");
            let first =
                PathBuf::from(env::var_os("CH_TEST_STATE").unwrap()).join(format!("saw-{tool}"));
            if (fail == "install" || fail == "after" || fail == "fallback") && !first.exists() {
                fs::write(first, b"1").unwrap();
                process::exit(1)
            }
            if fail == "after" {
                process::exit(29)
            }
            println!("/fixture path/{tool}")
        }
        _ => panic!("{name} {args:?}"),
    }
}
fn snapshot(root: &Path, dir: &Path, out: &mut BTreeMap<PathBuf, Vec<u8>>) {
    if !dir.exists() {
        return;
    }
    for entry in fs::read_dir(dir).unwrap() {
        let p = entry.unwrap().path();
        let ty = p.symlink_metadata().unwrap().file_type();
        let bytes = if ty.is_dir() {
            snapshot(root, &p, out);
            b"dir".to_vec()
        } else if ty.is_symlink() {
            fs::read_link(&p)
                .unwrap()
                .as_os_str()
                .as_encoded_bytes()
                .to_vec()
        } else {
            fs::read(&p).unwrap()
        };
        out.insert(p.strip_prefix(root).unwrap().to_owned(), bytes);
    }
}
fn main() {
    let args: Vec<_> = env::args().collect();
    let name = Path::new(&args[0]).file_name().unwrap().to_str().unwrap();
    if NAMES.contains(&name) {
        mock(name, &args[1..]);
        return;
    }
    assert_eq!(args.len(), 6);
    let old = fs::read(&args[1]).unwrap();
    let binary = fs::canonicalize(&args[2]).unwrap();
    let plan = fs::canonicalize(&args[3]).unwrap();
    let launch = fs::read(&args[4]).unwrap();
    let root = PathBuf::from(&args[5]);
    fs::create_dir(&root).unwrap();
    let root = fs::canonicalize(root).unwrap();
    let old_text = std::str::from_utf8(&old).unwrap();
    let fixed: Vec<(&str, &str)> = old_text
        .lines()
        .filter_map(|line| {
            let (tool, expression) = line.trim().split_once(") executable=${")?;
            let (variable, _) = expression.split_once(":?")?;
            Some((tool, variable))
        })
        .collect();
    assert!(fixed.len() >= 2);
    let mut count = 0;
    let mut errors = 0;
    for (case, query, fail) in [
        ("plain", "", ""),
        ("existing query", "?x=y&request=stale", ""),
        ("sed failure", "?request=stale", "sed"),
    ] {
        let (hosted, mise) = (true, true);
        for foreign in [false, true] {
            let replay = |new: bool| {
                let dir = root.join("case");
                if dir.exists() {
                    fs::remove_dir_all(&dir).unwrap()
                }
                let owner = if foreign {
                    root.join("installer path with spaces")
                } else {
                    dir.clone()
                };
                if foreign && owner.exists() {
                    fs::remove_dir_all(&owner).unwrap()
                }
                fs::create_dir_all(owner.join(".chrono-harness/ci")).unwrap();
                fs::create_dir_all(&dir).unwrap();
                fs::create_dir_all(dir.join(".config/mise/conf.d")).unwrap();
                fs::write(
                    dir.join(".config/mise/conf.d/chrono-harness.toml"),
                    format!("url = \"https://github.com/tool{query}\"\n"),
                )
                .unwrap();
                fs::create_dir(dir.join("path")).unwrap();
                fs::create_dir(dir.join("temp")).unwrap();
                fs::create_dir(dir.join("observed")).unwrap();
                let self_path = env::current_exe().unwrap();
                for tool in NAMES {
                    if (*tool == "mise" && !mise) || fail.strip_prefix('-') == Some(*tool) {
                        continue;
                    }
                    symlink(&self_path, dir.join("path").join(tool)).unwrap()
                }
                fs::write(owner.join(ENTRY), if new { &launch } else { &old }).unwrap();
                fs::copy(&plan, owner.join(".chrono-harness/ci/component.json")).unwrap();
                let seeds = owner.join(".chrono-harness/ci/seeds");
                fs::create_dir(&seeds).unwrap();
                symlink(
                    &binary,
                    seeds.join(if cfg!(target_os = "macos") {
                        "chrono-host-bootstrap-macos-aarch64"
                    } else {
                        "chrono-host-bootstrap-linux-x86_64"
                    }),
                )
                .unwrap();
                let mut cmd = Command::new("/bin/sh");
                if foreign {
                    cmd.arg(owner.join(ENTRY));
                } else {
                    cmd.arg(ENTRY);
                }

                cmd.current_dir(&dir)
                    .env("PWD", &dir)
                    .env("PATH", dir.join("path"))
                    .env(
                        "CH_TEST_INPUT",
                        format!("url = \"https://github.com/tool{query}\"\n"),
                    )
                    .env("CH_TEST_TRACE", dir.join("calls"))
                    .env("CH_TEST_FAIL", fail)
                    .env("CH_TEST_STATE", dir.join("observed"))
                    .env("GITHUB_ACTIONS", if hosted { "true" } else { "false" })
                    .env_remove("RUNNER_TEMP")
                    .env("MISE_TRUSTED_CONFIG_PATHS", "incoming")
                    .env(
                        "GITHUB_PATH",
                        if fail == "bad-path" {
                            dir.join("not-existing/output")
                        } else {
                            dir.join("github_path")
                        },
                    );
                if fail != "no-temp" {
                    cmd.env("RUNNER_TEMP", dir.join("temp"));
                }
                for &(tool, var) in &fixed {
                    cmd.env_remove(var);
                    if (fail == "first" && tool == "chrono-harness")
                        || (fail == "later" && tool == "chrono-worktree")
                    {
                        continue;
                    }
                    let folder = dir.join("temp/chrono-component.seed");
                    fs::create_dir_all(&folder).unwrap();
                    let path = folder.join(tool);
                    fs::write(&path, b"fixed").unwrap();
                    fs::set_permissions(
                        &path,
                        fs::Permissions::from_mode(if fail == "not-executable" {
                            0o644
                        } else {
                            0o755
                        }),
                    )
                    .unwrap();
                    cmd.env(
                        var,
                        if fail == "outside" {
                            dir.join(tool)
                        } else {
                            path
                        },
                    );
                }
                let out = cmd.output().unwrap();
                let trace = fs::read(dir.join("calls")).unwrap_or_default();
                let mut files = BTreeMap::new();
                snapshot(&dir, &dir.join(".chrono-harness/bin"), &mut files);
                snapshot(&dir, &dir.join("temp"), &mut files);
                if let Ok(x) = fs::read(dir.join("github_path")) {
                    files.insert("github_path".into(), x);
                }
                (out, trace, files)
            };
            let a = replay(false);
            let b = replay(true);
            count += 1;
            assert_eq!(a.0.status.code(), Some(if fail == "sed" { 17 } else { 0 }));
            assert!(String::from_utf8_lossy(&a.1)
                .lines()
                .any(|s| s.starts_with("sed ")));
            assert_eq!(a.2.contains_key(Path::new("github_path")), fail != "sed");

            if a != b {
                errors += 1;
                eprintln!(
                    "{case}: original {:?} {:?} ; candidate {:?} {:?} ; trace {} files {}",
                    a.0.status.code(),
                    String::from_utf8_lossy(&a.0.stderr),
                    b.0.status.code(),
                    String::from_utf8_lossy(&b.0.stderr),
                    a.1 == b.1,
                    a.2 == b.2
                );
                if a.1 != b.1 {
                    let x = String::from_utf8_lossy(&a.1);
                    let y = String::from_utf8_lossy(&b.1);
                    eprintln!(
                        "first trace difference: {:?}",
                        x.lines().zip(y.lines()).find(|(a, b)| a != b)
                    );
                }
            }
            println!(
                "{} {case}: {:?}; {} calls; {} entries",
                if foreign { "foreign" } else { "root" },
                a.0.status.code(),
                a.1.iter().filter(|b| **b == 10).count(),
                a.2.len()
            );
        }
    }
    assert_eq!(count, 6);
    assert_eq!(errors, 0);
}
