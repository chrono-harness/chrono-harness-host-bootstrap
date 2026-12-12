use std::{env, fs, path::PathBuf};
fn main() {
    let args: Vec<PathBuf> = env::args_os().skip(1).map(PathBuf::from).collect();
    let mut count = 0;
    let mut errors = 0;
    for f in fs::read_dir(&args[1]).unwrap() {
        let name = f.unwrap().file_name();
        if !name
            .to_str()
            .unwrap()
            .starts_with(args[2].to_str().unwrap())
        {
            continue;
        }
        count += 1;
        let a = args[0].join(&name).canonicalize().unwrap();
        let b = args[1].join(&name).canonicalize().unwrap();
        for key in [
            "stdout",
            "stderr",
            "calls",
            "work dir/build.jsonl",
            "work dir/cargo.jsonl",
            "work dir/tests.log",
            "physical dir/debug/chrono-harness",
            "physical dir/debug/chrono-diagnostics",
            "work dir/test-bin/git",
            "work dir/test-bin/chrono-harness",
        ] {
            let read = |d: &PathBuf| {
                let p = d.join(key);
                if p.is_symlink() {
                    return Some(
                        fs::read_link(&p)
                            .unwrap()
                            .to_string_lossy()
                            .replace(d.to_str().unwrap(), "<root>"),
                    );
                }
                fs::read_to_string(p)
                    .ok()
                    .map(|s| s.replace(d.to_str().unwrap(), "<root>"))
            };
            let normalize = |value: Option<String>, old: bool| {
                if key != "calls" {
                    return value;
                }
                value.map(|s| {
                    s.lines()
                        .filter_map(|line| {
                            let role = line.split_once(' ').unwrap().0;
                            if old
                                && matches!(
                                    role,
                                    "map" | "coverage" | "runner" | "declaration" | "python3"
                                )
                            {
                                return None;
                            }
                            if role == "chrono-judge-filemap" {
                                let (prefix, stdin) = line.split_once(" stdin=").unwrap();
                                if stdin != "\"\"" {
                                    let expected = if old {
                                        include_str!("closure-request.json")
                                    } else {
                                        include_str!("typed-request.json")
                                    };
                                    assert_eq!(stdin, format!("{expected:?}"), "closure request");
                                    return Some(format!("{prefix} stdin=<closure fixture>"));
                                }
                            }
                            Some(line.to_string())
                        })
                        .collect::<Vec<_>>()
                        .join("\n")
                })
            };
            let (old, new) = (normalize(read(&a), true), normalize(read(&b), false));
            if old != new {
                errors += 1;
                eprintln!("{} {key}: {:?} != {:?}", name.to_string_lossy(), old, new)
            }
        }
    }
    println!("{count} comparisons, {errors} differences");
    assert!(count > 0 && errors == 0);
}
