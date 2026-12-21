#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{expect, policy::artifact_identity::legacy_run_name};
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::verified_bindings::artifact_identity::legacy_run_name;
#[cfg(not(verus_keep_ghost))]
#[path = "support/expect.rs"]
mod expectation;
#[cfg(not(verus_keep_ghost))]
use expectation::expect;
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn legacy_names_reject_other_allocators_and_non_hexadecimal_suffixes() {
    expect(!legacy_run_name(b"check-0123456789abcdef"));
    let mut uppercase = [b'0'; 38];
    uppercase[37] = b'F';
    let bytes = uppercase.as_slice();
    let accepted = legacy_run_name(bytes);
    proof {
        assert(bytes@[37] == 70);
        assert(!super::policy::artifact_identity::hash_byte(bytes@[37]));
    }
    expect(!accepted);
}
}

#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::native_scratch::{maintain, maintain_legacy, run};
#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::{OsStr, OsString},
    fs::{self, File},
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    time::{Duration, SystemTime},
};
#[cfg(not(verus_keep_ghost))]
use tempfile::TempDir;

#[cfg(not(verus_keep_ghost))]
struct Host {
    root: TempDir,
    git: PathBuf,
    child: PathBuf,
}
#[cfg(not(verus_keep_ghost))]
impl Host {
    fn new() -> Self {
        let root = TempDir::new().unwrap();
        let git = root.path().join("git");
        let child = root.path().join("fixture-native");
        for name in [&git, &child] {
            symlink(env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"), name).unwrap();
        }
        Self { root, git, child }
    }
    fn run(&self, code: &str) -> u8 {
        run(
            self.root.path(),
            self.child.as_os_str(),
            &[OsString::from(code)],
            self.git.as_os_str(),
        )
        .unwrap()
    }
    fn business(&self) -> PathBuf {
        self.root.path().join("target/native-checks")
    }
    fn remaining(&self) -> Vec<PathBuf> {
        fs::read_dir(self.business())
            .unwrap()
            .map(|r| r.unwrap().path())
            .collect()
    }
    fn maintain(&self) -> usize {
        maintain(self.root.path(), 2, self.git.as_os_str()).unwrap()
    }
}
#[cfg(not(verus_keep_ghost))]
fn expire(p: &Path) {
    File::open(p)
        .unwrap()
        .set_modified(SystemTime::UNIX_EPOCH + Duration::from_secs(10))
        .unwrap();
}

#[cfg(not(verus_keep_ghost))]
fn age_contents(path: &Path) {
    for entry in fs::read_dir(path).unwrap() {
        let entry = entry.unwrap();
        if entry.file_type().unwrap().is_file() {
            expire(&entry.path());
        }
    }
    expire(path);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unknown_markers_and_nested_checkouts_do_not_block_a_large_idle_sibling() {
    let h = Host::new();
    assert_eq!(h.run("1"), 1);
    let large = h.remaining().pop().unwrap();
    for i in 0..512 {
        fs::write(large.join(i.to_string()), "data").unwrap();
    }
    age_contents(&large);
    let unknown = h.business().join("check-0000000000000000");
    fs::create_dir(&unknown).unwrap();
    expire(&unknown);
    assert_eq!(h.run("2"), 2);
    let repo = h
        .remaining()
        .into_iter()
        .find(|p| p != &large && p != &unknown)
        .unwrap();
    fs::write(repo.join(".git"), "gitdir: ../original").unwrap();
    age_contents(&repo);
    fs::write(large.join("511"), "recent").unwrap();
    assert_eq!(h.maintain(), 0);
    expire(&large.join("511"));
    let started = std::time::Instant::now();
    assert_eq!(h.maintain(), 1);
    eprintln!(
        "512 entries, mock Git, maintenance elapsed {:?}",
        started.elapsed()
    );
    assert!(!large.exists());
    assert!(unknown.exists() && repo.exists());
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn rewriting_an_existing_member_preserves_the_whole_allocation() {
    let h = Host::new();
    assert_eq!(h.run("3"), 3);
    let p = h.remaining().pop().unwrap();
    let nested = p.join("deeper");
    fs::create_dir(&nested).unwrap();
    let output = nested.join("original");
    fs::write(&output, "old").unwrap();
    for path in [
        &p,
        &nested,
        &output,
        &p.join("object"),
        &p.join(".chrono-native-owner"),
    ] {
        expire(path);
    }
    fs::write(&output, "new").unwrap();
    assert_eq!(h.maintain(), 0);
    assert_eq!(fs::read(output).unwrap(), b"new");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn success_releases_and_failure_preserves_until_expired_without_readers() {
    let h = Host::new();
    assert_eq!(h.maintain(), 0);
    assert_eq!(h.run("0"), 0);
    assert!(h.remaining().is_empty());
    assert_eq!(h.run("42"), 42);
    let p = h.remaining().pop().unwrap();
    assert_eq!(fs::read(p.join("object")).unwrap(), b"compiled");
    assert_eq!(h.maintain(), 0);
    let reader = File::open(&p).unwrap();
    reader.lock_shared().unwrap();
    age_contents(&p);
    assert_eq!(h.maintain(), 0);
    drop(reader);
    assert_eq!(h.maintain(), 1);
    assert!(!p.exists());
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn tracked_replaced_and_linked_paths_are_preserved() {
    let h = Host::new();
    assert_eq!(h.run("9"), 9);
    let p = h.remaining().pop().unwrap();
    age_contents(&p);
    let name = p.strip_prefix(h.root.path()).unwrap().join("source");
    let mut tracked = name.as_os_str().as_encoded_bytes().to_vec();
    tracked.push(0);
    fs::write(h.root.path().join("tracked"), tracked).unwrap();
    assert_eq!(h.maintain(), 0);
    fs::remove_file(h.root.path().join("tracked")).unwrap();
    let outside = h.root.path().join("original");
    fs::rename(&p, &outside).unwrap();
    symlink(&outside, &p).unwrap();
    assert_eq!(h.maintain(), 0);
    assert!(outside.join("object").exists());
    fs::remove_file(&p).unwrap();
    fs::create_dir(&p).unwrap();
    fs::copy(
        outside.join(".chrono-native-owner"),
        p.join(".chrono-native-owner"),
    )
    .unwrap();
    fs::write(p.join("unexpected"), "keep").unwrap();
    expire(&p);
    assert_eq!(h.maintain(), 0);
    assert!(p.join("unexpected").exists());
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn missing_git_and_symlinked_business_fail_before_removal() {
    let h = Host::new();
    assert_eq!(h.run("1"), 1);
    let p = h.remaining().pop().unwrap();
    expire(&p);
    assert!(maintain(h.root.path(), 1, OsStr::new("/missing-git-for-test")).is_err());
    assert!(p.exists());
    let old = h.root.path().join("elsewhere");
    fs::rename(h.business(), &old).unwrap();
    symlink(old, h.business()).unwrap();
    assert!(maintain(h.root.path(), 1, h.git.as_os_str()).is_err());
    assert!(maintain(h.root.path(), 0, h.git.as_os_str()).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn runner_legacy_sweep_keeps_other_formats_tracked_paths_and_active_readers() {
    let h = Host::new();
    let business = h.business();
    fs::create_dir_all(&business).unwrap();
    let make = |suffix: &str| {
        let path = business.join(format!("check-{suffix}"));
        fs::create_dir(&path).unwrap();
        fs::write(path.join("original"), b"retained").unwrap();
        age_contents(&path);
        path
    };
    let expired = make(&"0".repeat(32));
    let locked = make(&"a".repeat(32));
    let unmarked = make(&"d".repeat(32));
    for p in [&expired, &locked] {
        use std::os::unix::fs::MetadataExt;
        let m = p.symlink_metadata().unwrap();
        fs::write(
            p.join(".chrono-native-owner"),
            format!("{} {}\n", m.dev(), m.ino()),
        )
        .unwrap();
        age_contents(p);
    }
    let tracked = make(&"f".repeat(32));
    let young = make(&"9".repeat(32));
    let modern = make(&"c".repeat(16));
    let uppercase = make(&"B".repeat(32));
    let alias = business.join(format!("check-{}", "3".repeat(32)));
    symlink(&uppercase, &alias).unwrap();
    File::open(&young)
        .unwrap()
        .set_modified(SystemTime::now())
        .unwrap();
    fs::write(
        h.root.path().join("tracked"),
        [
            tracked
                .strip_prefix(h.root.path())
                .unwrap()
                .as_os_str()
                .as_encoded_bytes(),
            b"/original\0",
        ]
        .concat(),
    )
    .unwrap();
    let lease = File::open(&locked).unwrap();
    lease.lock_shared().unwrap();
    // Existing hosts select only the generated, marked 16-byte layout.
    assert_eq!(h.maintain(), 0);
    let mut output = Vec::new();
    maintain_legacy(h.root.path(), 2, h.git.as_os_str(), &mut output).unwrap();
    assert_eq!(
        output,
        format!("removed {}\n", expired.display()).as_bytes()
    );
    assert!(!expired.exists());
    for retained in [
        &locked, &tracked, &young, &modern, &uppercase, &alias, &unmarked,
    ] {
        assert_eq!(fs::read(retained.join("original")).unwrap(), b"retained");
    }
    drop(lease);
    output.clear();
    maintain_legacy(h.root.path(), 2, h.git.as_os_str(), &mut output).unwrap();
    assert_eq!(output, format!("removed {}\n", locked.display()).as_bytes());
    assert!(!locked.exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn nested_maintenance_uses_the_parent_lock_and_rejects_a_missing_descriptor() {
    use std::os::{fd::AsRawFd, unix::process::CommandExt};
    use std::process::Command;
    let host = TempDir::new().unwrap();
    let parent = File::open("/").unwrap();
    parent.lock().unwrap();
    let fd = parent.as_raw_fd();
    let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-test-native-maintain"));
    child
        .current_dir(host.path())
        .arg("86400")
        .env("CHRONO_PROCESS_FDS", fd.to_string());
    // SAFETY: fcntl is async-signal-safe. Only the child clears CLOEXEC.
    unsafe {
        child.pre_exec(move || {
            if libc::fcntl(fd, libc::F_SETFD, 0) < 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    // A concurrent child waiting for this lock can inherit a pipe writer
    // during spawn. Wait for our child's exit without waiting for pipe EOF.
    let status = child.status().unwrap();
    assert!(status.success(), "{status}");
    assert!(matches!(
        File::open("/").unwrap().try_lock(),
        Err(std::fs::TryLockError::WouldBlock)
    ));
    drop(parent);
    let result = Command::new(env!("CARGO_BIN_EXE_chrono-test-native-maintain"))
        .current_dir(host.path())
        .arg("86400")
        .env("CHRONO_PROCESS_FDS", "-1")
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&result.stderr).contains("invalid process descriptor"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn legacy_retention_arguments_match_the_deployed_maintenance_entry() {
    use std::os::unix::ffi::OsStrExt;
    use std::process::Command;
    let host = TempDir::new().unwrap();
    let run = |arg: &OsStr| {
        Command::new(env!("CARGO_BIN_EXE_chrono-test-native-maintain"))
            .current_dir(host.path())
            .arg(arg)
            .output()
            .unwrap()
    };
    for value in ["1", "+5", " 2 ", "1_0", "００３", "18446744073709551616"] {
        let out = run(OsStr::new(value));
        assert_eq!(out.status.code(), Some(0), "{value} {:?}", out.stderr);
        assert!(out.stdout.is_empty() && out.stderr.is_empty());
    }
    for (value, expected) in [
        ("-1", "retention must be positive"),
        ("0", "retention must be positive"),
        ("invalid", "argument seconds: invalid int value: 'invalid'"),
        ("1__0", "argument seconds: invalid int value: '1__0'"),
        ("--unknown", "the following arguments are required: seconds"),
    ] {
        let out = run(OsStr::new(value));
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            format!("usage: native-check.py [-h] seconds\nnative-check.py: error: {expected}\n")
        );
    }
    let invalid = run(OsStr::from_bytes(&[0xff]));
    assert!(
        String::from_utf8(invalid.stderr)
            .unwrap()
            .contains(r"'\udcff'")
    );
    let help = run(OsStr::new("--help"));
    assert_eq!(help.status.code(), Some(0));
    assert!(help.stderr.is_empty());
    let text = String::from_utf8(help.stdout).unwrap();
    assert!(text.starts_with(
        "usage: native-check.py [-h] seconds\n\nCollect native-check Cargo originals"
    ));
    assert!(text.ends_with("  -h, --help  show this help message and exit\n"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn huge_legacy_cutoff_requires_a_directory_and_successful_git_snapshot() {
    use std::process::Command;
    let host = Host::new();
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_chrono-test-native-maintain"))
            .current_dir(host.root.path())
            .env("PATH", host.root.path())
            .arg("9".repeat(309))
            .output()
            .unwrap()
    };
    assert_eq!(run().status.code(), Some(0));
    fs::create_dir_all(host.root.path().join("target/native-checks")).unwrap();
    let result = run();
    assert_eq!(result.status.code(), Some(1), "{:?}", result.stderr);
    assert!(result.stdout.is_empty());
    assert!(
        String::from_utf8(result.stderr)
            .unwrap()
            .ends_with("OverflowError: int too large to convert to float\n")
    );
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn scratch_creation_and_cleanup_require_successful_observations() {
    use chrono_host_bootstrap::native_scratch::*;
    assert_eq!(optional_path::<u8, _>(Err((true, 3))), Ok(None));
    assert_eq!(optional_path::<u8, _>(Err((false, 3))), Err(3));
    assert_eq!(optional_path::<_, u8>(Ok(7)), Ok(Some(7)));
    assert_eq!(
        ensure_component::<_, u8, _, _>(false, || panic!(), || Ok(8)),
        Ok(8)
    );
    assert_eq!(
        ensure_component::<u8, _, _, _>(true, || Err((false, 1)), || panic!()),
        Err(1)
    );
    assert_eq!(ensure_component(true, || Err((true, 1)), || Ok(8)), Ok(8));
    assert_eq!(
        cleanup_existing::<(), u8, _, _>(false, || panic!(), |_| panic!()),
        Ok(())
    );
    assert_eq!(
        cleanup_existing(true, || Err::<(), _>(4), |_| panic!()),
        Err(4)
    );
    assert_eq!(cleanup_existing(true, || Ok(5), |n| Err(n)), Err(5));
    assert_eq!(
        cleanup_existing(true, || Ok::<_, u8>(5), |_| Ok(false)),
        Ok(())
    );
    assert_eq!(check_tracked_name(true, None::<u8>, || 1), Ok(None));
    assert_eq!(check_tracked_name(false, None::<u8>, || 1), Err(1));
    assert_eq!(check_tracked_name(false, Some(4), || 1), Ok(Some(4)));
    assert!(allocation_name(Some(b"check-0123456789abcdef"), b"check-"));
    for name in [
        None,
        Some(&b"wrong-0123456789abcdef"[..]),
        Some(b"check-0123456789abcde!"),
        Some(b"check-0123456789abcde"),
    ] {
        assert!(!allocation_name(name, b"check-"));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn payload_removal_never_targets_the_owner_marker() {
    use chrono_host_bootstrap::native_scratch::*;
    let marker = ".chrono-native-owner";
    assert_eq!(
        remove_member::<u8, _, _, _>(Some(marker), marker, || panic!(), || panic!(), || panic!()),
        Ok(())
    );
    assert_eq!(
        remove_member(None, marker, || Ok(false), || panic!(), || Err(4)),
        Err(4)
    );
    assert_eq!(
        remove_member(Some("sub"), marker, || Ok(true), || Err(5), || panic!()),
        Err(5)
    );
    assert_eq!(
        remove_member(Some("file"), marker, || Err(6), || panic!(), || panic!()),
        Err(6)
    );
    assert_eq!(remove_marker::<u8, _>(false, || panic!()), Ok(()));
    assert_eq!(remove_marker(true, || Err(7)), Err(7));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn idle_walk_preserves_the_newest_time_and_rejects_unknown_subtrees() {
    use chrono_host_bootstrap::native_scratch::inspect_member;
    let mut stack = vec![1];
    let newer = |old: &u64, next: &u64| next > old;
    for (same, git) in [(false, false), (true, true)] {
        assert_eq!(
            inspect_member(
                &mut stack,
                7,
                same,
                git,
                true,
                false,
                false,
                || panic!(),
                newer,
                || panic!()
            ),
            Ok::<_, u8>(None)
        );
    }
    assert_eq!(
        inspect_member(
            &mut stack,
            7,
            true,
            false,
            false,
            false,
            true,
            || Ok(4),
            newer,
            || panic!()
        ),
        Ok::<_, u8>(Some(7))
    );
    assert_eq!(
        inspect_member(
            &mut stack,
            7,
            true,
            false,
            true,
            false,
            false,
            || Ok(8),
            newer,
            || Err(5)
        ),
        Err(5)
    );
    assert_eq!(
        inspect_member(
            &mut stack,
            7,
            true,
            false,
            true,
            false,
            false,
            || Err(6),
            newer,
            || panic!()
        ),
        Err(6)
    );
    assert_eq!(stack, [1]);
    assert_eq!(
        inspect_member(
            &mut stack,
            7,
            true,
            false,
            true,
            false,
            false,
            || Ok(9),
            newer,
            || Ok(2)
        ),
        Ok::<_, u8>(Some(9))
    );
    assert_eq!(stack, [1, 2]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn only_owned_idle_unchanged_directories_return_the_lease() {
    use chrono_host_bootstrap::native_scratch::*;
    for elapsed in [None, Some(9)] {
        assert_eq!(
            admitted_lease(3, Some(10), elapsed, || panic!(), || panic!(), || panic!()),
            Ok::<_, u8>(None)
        );
    }
    assert_eq!(
        admitted_lease(
            3,
            Some(10),
            Some(10),
            || Ok(false),
            || panic!(),
            || panic!()
        ),
        Ok::<_, u8>(None)
    );
    assert_eq!(
        admitted_lease(
            3,
            Some(10),
            Some(10),
            || Ok(true),
            || Ok(Some(21599)),
            || panic!()
        ),
        Ok::<_, u8>(None)
    );
    assert_eq!(
        admitted_lease(
            3,
            Some(10),
            Some(10),
            || Ok(true),
            || Ok(Some(21600)),
            || Err(4)
        ),
        Err(4)
    );
    assert_eq!(
        admitted_lease(
            3,
            Some(10),
            Some(10),
            || Ok(true),
            || Ok(Some(21600)),
            || Ok(true)
        ),
        Ok::<_, u8>(Some(3))
    );
    assert_eq!(
        admitted_lease(3, None, None, || Ok(true), || panic!(), || Ok(false)),
        Ok::<_, u8>(None)
    );
    assert_eq!(
        admitted_lease(3, None, None, || Ok(true), || panic!(), || Ok(true)),
        Ok::<_, u8>(Some(3))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sweep_keeps_prior_diagnostics_and_only_counts_removals() {
    use chrono_host_bootstrap::native_scratch::record_removal;
    let mut failures = vec!["first".into()];
    assert_eq!(
        record_removal(7, &mut failures, Err("second"), String::from, || panic!()),
        Ok(7)
    );
    assert_eq!(
        record_removal(7, &mut failures, Ok(false), |_| panic!(), || "overflow"),
        Ok(7)
    );
    assert_eq!(
        record_removal(7, &mut failures, Ok(true), |_| panic!(), || "overflow"),
        Ok(8)
    );
    assert_eq!(
        record_removal(
            usize::MAX,
            &mut failures,
            Ok(true),
            |_| panic!(),
            || "overflow"
        ),
        Err("overflow")
    );
    assert_eq!(failures, ["first", "second"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scratch_disposal_requires_a_lease_and_keeps_the_marker_until_contents_are_gone() {
    use chrono_host_bootstrap::native_scratch::*;
    assert_eq!(
        dispose_owned::<(), u8, _, _, _>(Ok(None), || panic!(), || panic!(), || panic!()),
        Ok(false)
    );
    assert_eq!(
        dispose_owned(Ok(Some(1)), || Err(7), || panic!(), || panic!()),
        Err(7)
    );
    assert_eq!(
        dispose_owned(Ok(Some(1)), || Ok(()), || Err(8), || panic!()),
        Err(8)
    );
    assert_eq!(
        dispose_owned(Ok(Some(1)), || Ok(()), || Ok(()), || Err(9)),
        Err(9)
    );
    assert_eq!(
        dispose_owned::<_, u8, _, _, _>(Ok(Some(1)), || Ok(()), || Ok(()), || Ok(())),
        Ok(true)
    );
    assert_eq!(remove_entry(false, || panic!(), || Err(2)), Err(2));
    assert_eq!(
        entry_time::<u64, u8, _>(false, false, || panic!()),
        Ok(None)
    );
    assert_eq!(entry_time::<u64, u8, _>(true, true, || panic!()), Ok(None));
    assert_eq!(entry_time::<u64, u8, _>(true, false, || Err(6)), Err(6));
    assert_eq!(
        component_root(|s| s == ".chrono-harness/native-check"),
        Some(".chrono-harness/native-check")
    );
    assert_eq!(component_root(|_| false), None);
    assert_eq!(visit(false, false, true, false, false), Visit::Reject);
    assert_eq!(visit(true, true, true, false, false), Visit::Reject);
    assert_eq!(visit(true, false, false, false, true), Visit::Leaf);
    assert_eq!(visit(true, false, true, false, false), Visit::Descend);
    assert_eq!(visit(true, false, false, false, false), Visit::Reject);
    assert_eq!(open_component(Err((true, 1)), || Ok(6)), Ok(6));
    assert_eq!(
        open_component::<u8, _, _>(Err((false, 2)), || panic!()),
        Err(2)
    );
    assert_eq!(
        prepare_owned(Ok(()), || Ok(2), || Err::<(), _>(8), |_, _, _| panic!()),
        Err(8)
    );
    assert_eq!(
        prepare_owned(
            Ok(()),
            || Ok(2),
            || Ok(3),
            |t, p, s| {
                assert_eq!((*t, *p, s), (2, 3, 86400));
                Err(19)
            }
        ),
        Err(19)
    );
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn maintenance_inheritance_does_not_mask_descriptor_and_lock_failures() {
    use chrono_host_bootstrap::native_scratch::*;
    assert_eq!(descriptor(None), None);
    assert_eq!(descriptor(Some(2)), None);
    assert_eq!(descriptor(Some(3)), Some(3));
    assert_eq!(
        choose_lock::<u8, u8, _, _>(
            3,
            |i| match i {
                0 => Ok(None),
                1 => Err(8),
                _ => panic!(),
            },
            || panic!()
        )
        .0,
        Err(8)
    );
    assert_eq!(
        choose_lock::<_, u8, _, _>(
            3,
            |i| match i {
                0 => Ok(None),
                1 => Ok(Some(42)),
                _ => panic!(),
            },
            || panic!()
        )
        .0,
        Ok(42)
    );
    assert_eq!(
        choose_lock::<_, u8, _, _>(2, |_| Ok(None), || Ok(14)).0,
        Ok(14)
    );
    assert_eq!(inherited_lock::<_, u8, _>(1, false, |_| panic!()), Ok(None));
    assert_eq!(inherited_lock(1, true, |_| Err(7)), Err(7));
    assert_eq!(tracked_entry::<u8, _, _>(None, || 7), Err(7));
    assert_eq!(next_removed(usize::MAX, true), None);
    assert_eq!(next_removed(7, false), Some(7));
    assert_eq!(sweep_count(3, 1, || "one preserved"), Err("one preserved"));
    assert_eq!(sweep_result::<()>(true, true, || panic!()), Ok(false));
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn legacy_overflow_and_missing_directory_keep_maintenance_order() {
    use chrono_host_bootstrap::native_scratch::*;
    assert_eq!(limited_magnitude(310, 309, || panic!()), None);
    assert_eq!(limited_magnitude(309, 309, || Some(9)), Some(9));
    assert_eq!(decimal_digit(29, |c| c >= 10).0, Some(9));
    assert_eq!(decimal_digit(7, |_| true).0, Some(7));
    assert_eq!(decimal_digit(7, |_| false).0, None);
    assert_eq!(
        retention(Some(0), false, 1, || panic!()),
        Retention::NonPositive
    );
    assert_eq!(
        retention(Some(1), true, 1, || panic!()),
        Retention::NonPositive
    );
    assert_eq!(retention(None, false, 310, || panic!()), Retention::Invalid);
    assert_eq!(
        retention(Some(1), false, 308, || panic!()),
        Retention::Sweep(Some(1))
    );
    assert_eq!(
        retention(Some(u64::MAX), false, 309, || false),
        Retention::Sweep(None)
    );
    assert_eq!(
        allow_maintenance::<(), (), (), _, _, _, _>(
            Some(0),
            7,
            || panic!(),
            || panic!(),
            || panic!()
        ),
        Err(7)
    );
    assert_eq!(
        allow_maintenance::<_, (), (), _, _, _, _>(None, 7, || Ok(1), || Ok(None), || panic!()),
        Ok(None)
    );
    assert_eq!(
        allow_maintenance::<_, _, (), _, _, _, _>(None, 7, || Ok(1), || Ok(Some(2)), || Err(3)),
        Err(3)
    );
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn lease_handoff_and_removal_require_the_original_identity() {
    use chrono_host_bootstrap::native_scratch::*;
    assert_eq!(duplicate_result(-1, || 13), Err(13));
    assert_eq!(duplicate_result(4, || panic!()), Ok::<_, u8>(4));
    assert_eq!(
        publish_claim(Ok(9), |_| Err(2), || panic!(), |_| panic!()),
        Err(2)
    );
    assert_eq!(
        publish_claim(Ok(9), |_| Ok(()), || Err(3), |_| panic!()),
        Err(3)
    );
    let step = std::cell::Cell::new(0);
    assert_eq!(
        publish_claim(
            Ok(9),
            |l| {
                assert_eq!(*l, 9);
                step.set(1);
                Ok(())
            },
            || {
                assert_eq!(step.get(), 1);
                step.set(2);
                Ok(())
            },
            |l| {
                assert_eq!((step.get(), *l), (2, 9));
                Ok(())
            }
        ),
        Ok::<_, u8>(9)
    );
    assert_eq!(try_exclusive(3, Err(None)), Ok::<_, u8>(None));
    assert_eq!(try_exclusive(3, Err(Some(5))), Err(5));
    assert_eq!(
        remove_current(Ok(None::<u8>), |_| panic!(), 7, || panic!()),
        Ok(0)
    );
    assert_eq!(
        remove_current(Ok(Some(9)), |_| Ok(false), 7, || panic!()),
        Err(7)
    );
    assert_eq!(
        remove_current(Ok(Some(9)), |l| Ok(*l == 9), 7, || 18),
        Ok(18)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn interrupted_walk_cannot_authorize_an_old_directory() {
    use chrono_host_bootstrap::native_scratch::*;
    assert_eq!(
        directory_age::<u8, u8, _, _, _>(false, || panic!(), |_| panic!(), |_| panic!()),
        Ok(None)
    );
    assert_eq!(
        directory_age(true, || Ok(4), |_| Err(8), |_| panic!()),
        Err(8)
    );
    assert_eq!(
        directory_age(true, || Ok::<_, u8>(4), |_| Ok(None), |_| panic!()),
        Ok(None)
    );
    let mut stack = vec![1, 2];
    assert_eq!(next_member::<_, u8, _>(&mut stack, Some(Err(4))), Err(4));
    assert_eq!(stack, [1, 2]);
    assert_eq!(next_member::<_, u8, u8>(&mut stack, None), Ok(None));
    assert_eq!(stack, [1]);
    assert_eq!(
        check_prefixes(3, |i| match i {
            0 => Ok(true),
            1 => Ok(false),
            _ => panic!(),
        })
        .0,
        Ok::<_, u8>(())
    );
    assert_eq!(
        check_prefixes(2, |i| if i == 0 { Ok(true) } else { Err(13) }).0,
        Err(13)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn maintenance_result_tracks_overflow_and_emits_only_completed_deletions() {
    use chrono_host_bootstrap::native_scratch::*;
    assert!(help_requested("--he", None));
    assert!(help_requested("-hh", Some(b"hh")));
    assert!(!help_requested("-hx", Some(b"hx")));
    assert!(negative_shape(true, false, Some((true, true, true))));
    assert!(!negative_shape(true, false, Some((true, false, true))));
    assert_eq!(decimal_value(55, || panic!()), Some(7));
    assert_eq!(decimal_value(65, || None), None);
    assert_eq!(digit_bound(None, true), 4300);
    assert_eq!(digit_bound(Some(0), true), 0);
    assert_eq!(
        sweep_window(None::<u8>, None, |_, _| panic!()),
        Ok::<_, u8>(true)
    );
    let overflow = sweep_window(Some(4), None, |_, _| panic!());
    assert_eq!(legacy_exit(overflow, || {}), Ok::<_, u8>(1));
    assert_eq!(legacy_exit(Err(9), || panic!()), Err(9));
    let mut failures = Vec::new();
    legacy_removal(
        Ok(false),
        &mut failures,
        || panic!(),
        |_: u8| panic!(),
        || panic!(),
    )
    .unwrap();
    legacy_removal(
        Ok(true),
        &mut failures,
        || Err(8),
        |e| format!("first {e}"),
        || panic!(),
    )
    .unwrap();
    assert_eq!(
        legacy_removal(
            Ok(true),
            &mut failures,
            || Ok(true),
            |_| panic!(),
            || Err(12)
        ),
        Err(12)
    );
    assert_eq!(failures, ["first 8"]);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn maintenance_options_preserve_help_errors_and_negative_numbers() {
    use chrono_host_bootstrap::native_scratch::{Argument::*, maintenance_argument as argument};
    assert_eq!(
        argument(true, Some("x"), Some("=x"), false, true, || panic!()),
        Unexpected("x")
    );
    assert_eq!(
        argument(true, None, None::<u8>, false, true, || panic!()),
        Help
    );
    assert_eq!(
        argument(false, None, None::<u8>, true, true, || panic!()),
        Missing
    );
    assert_eq!(
        argument(false, None, None::<u8>, false, true, || true),
        Seconds
    );
    assert_eq!(
        argument(false, None, None::<u8>, false, true, || false),
        Missing
    );
}
