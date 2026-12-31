#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::verified_bindings as policy;
#[cfg(verus_keep_ghost)]
#[path = "../../host-bootstrap/src/verified_bindings.rs"]
mod policy;

#[cfg(all(test, not(verus_keep_ghost)))]
#[path = "../../host-bootstrap/src/rustup_seed.rs"]
mod rustup_seed;

#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::bindings::native_platform_names;
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::download as archive_policy;
use policy::Executable;
#[cfg(verus_keep_ghost)]
use policy::bindings::native_platform_names;
#[cfg(verus_keep_ghost)]
use policy::download as archive_policy;

use vstd::prelude::*;
#[path = "support/expect.rs"]
mod expectation;
use expectation::expect;

#[path = "proof_support/host-bootstrap/construction.rs"]
mod construction_tests;

#[path = "proof_support/host-bootstrap/owner.rs"]
mod stage_tests;

#[path = "proof_support/host-bootstrap/original.rs"]
mod original_tests;

#[cfg(verus_keep_ghost)]
#[path = "bindings.rs"]
mod bindings_boundaries;

#[cfg(verus_keep_ghost)]
#[path = "native_scratch.rs"]
mod scratch_boundaries;

#[cfg(verus_keep_ghost)]
#[path = "template.rs"]
mod template_boundaries;

#[cfg(verus_keep_ghost)]
verus! {
#[cfg(verus_keep_ghost)]
fn closed_pipes_skip_file_delivery_and_logical_limits_differ() {
    use policy::compiler::request_limit;
    use policy::component_check::closure_bytes;
    let registry = request_limit("execution-methods");
    let evidence = request_limit("judge-evidence-v1");
    let graph = request_limit("closure-v1");
    let compiler = request_limit("compiler-output-v1");
    assert(registry == Ok::<u64,&str>(67108864));
    assert(evidence == Ok::<u64,&str>(134217728));
    assert(graph == Ok::<u64,&str>(268435456) && compiler == graph);
    let never = |_b: Vec<u8>| -> (out: Result<Vec<u8>,String>) requires false, { Ok(Vec::new()) };
    let failed = closure_bytes(0,17,true,vec![1u8,2u8],never);
    let closed = closure_bytes(0,0,false,vec![3u8],never);
    assert(failed matches Ok(v) && v@ == seq![1u8,2u8]);
    assert(closed matches Ok(v) && v@ == seq![3u8]);
}

#[cfg(verus_keep_ghost)]
fn preserve_read_failure_and_original_bytes<E>(err: E, stored: &[u8], wanted: &[u8]) {
    let failure = policy::shared::original_matches(Err(err), wanted);
    let missing = policy::shared::original_matches::<E>(Ok(None), wanted);
    let observed = policy::shared::original_matches::<E>(Ok(Some(stored)), wanted);
    assert(match failure { Err(v) => v == err, _ => false });
    assert(match missing { Ok(v) => v, _ => false });
    assert(match observed { Ok(v) => v == (stored@ == wanted@), _ => false });
}

#[cfg(verus_keep_ghost)]
fn transfer_cache_overlap_rejects_any_descendant(path: &[u8])
    requires policy::shared::overlaps(path@, vstd::utf8::encode_utf8(".chrono-harness/cache"@))
{
    let valid = policy::shared::isolated_transfer(path);
    assert(!valid);
}

#[cfg(verus_keep_ghost)]
fn selection_requires_all_registered_profiles(selected: &Vec<String>, declared: &Vec<String>) {
    let valid = policy::shared::declared_profiles(selected, declared);
    assert(valid ==> selected.len() > 0);
    assert(valid ==> forall|i: int| 0 <= i < selected.len()
        ==> policy::name_member(declared@, (#[trigger] selected@[i])@));
}


    fn positional_log_and_execution_can_have_different_owners() {
        use policy::cargo_commands::*;
        let words=["compile","host","produce"];
        let log=logging_target(&words);
        assert(log.0==Some(0usize) && log.1@=="produce"@);
        let args=vec!["compile".to_string(),"host".to_string(),"produce".to_string()];
        let actual=request(args.as_slice());
        assert(actual is Compile);
        let staged=vec!["construct-owner-stage".to_string(),"config".to_string(),"produce".to_string()];
        let shared=request(staged.as_slice());
        assert(shared is Produce);
        let flags=["x","--host-root","first","--host-root","last"];
        let root=flag_root(&flags);
        assert(root==Some(2usize));
    }

    fn cli_rejects_extra_values_and_invalid_template_names() {
        use policy::cargo_commands::*;
        assert(vstd::utf8::encode_utf8("development-check"@).len()==17) by (compute);
        let a=[1u8,2,3,4,5,6];
        let dev=entry(&a,"development-check","",None);
        assert(dev is Usage);
        let template=entry(&[1u8,2,3],"prepare-template","--template-repository",None);
        assert(template is Usage);
        let original=entry(&[1u8,2],"original-report-v1","",None);
        assert(original is Usage);
        let code=cli_exit(Ok::<u8,u8>(19),1,|_:u8| {});
        assert(code==19);
    }

    fn maintenance_rejects_extra_arguments_and_keeps_a_child_failure() {
        use policy::native_maintain::offline;
        let child=|_:u8| -> (r:Result<u8,u8>) ensures r==Ok(23u8) {Ok(23)};
        let status=offline(Some(1u8),true,child,||{},|_:u8|{});
        assert(status==2);
        let child=|_:u8| -> (r:Result<u8,u8>) ensures r==Ok(23u8) {Ok(23)};
        let status=offline(Some(1u8),false,child,||{},|_:u8|{});
        assert(status==23);
        let error=|_:u8| -> (r:Result<u8,u8>) ensures r==Err(4u8) {Err(4)};
        let status=offline(Some(1u8),false,error,||{},|_:u8|{});
        assert(status==1);
    }

    fn cli_dispatch_keeps_the_action_index_and_failure() {
        use policy::cargo_commands::*;
        let pre = |_:u8| -> (r:Result<(),usize>) ensures r==Err(1usize) { Err(1) };
        let select = |_:u8| -> (r:Result<(),usize>) ensures r==Err(2usize) { Err(2) };
        let ops = |_:u8| -> (r:Result<(),usize>) ensures r==Err(3usize) { Err(3) };
        let install = |_:u8,i:usize| -> (r:Result<(),usize>) ensures r==Err(i) { Err(i) };
        let stage = |_:u8| -> (r:Result<(),usize>) ensures r==Err(4usize) { Err(4) };
        let a = dispatch_step(BuildStep::Prerequisites,0,pre,select,ops,install,stage);
        let b = dispatch_step(BuildStep::Select,0,pre,select,ops,install,stage);
        let c = dispatch_step(BuildStep::Operations,0,pre,select,ops,install,stage);
        let d = dispatch_step(BuildStep::Install(17),0,pre,select,ops,install,stage);
        let e = dispatch_step(BuildStep::Stage,0,pre,select,ops,install,stage);
        assert(a==Err::<(),usize>(1) && b==Err::<(),usize>(2) && c==Err::<(),usize>(3));
        assert(d==Err::<(),usize>(17) && e==Err::<(),usize>(4));
    }

    fn cli_build_stops_on_participation_binding_and_publication_failures() {
        use policy::cargo_commands::*;
        let previous = |_:&u8| -> (r:Result<Option<u8>,u8>) ensures r==Err(3u8) { Err(3) };
        let build = |_:u8,_:Option<u8>| -> (r:Result<(),u8>) ensures r==Err(7u8) { Err(7) };
        let skipped = build_if_needed(Ok(true),0u8,previous,build);
        assert(skipped==Ok::<(),u8>(()));
        let blocked = build_if_needed(Ok(false),0u8,previous,build);
        assert(blocked==Err::<(),u8>(3));
        let emit = || -> (r:Result<(),u8>) ensures r==Err(4u8) { Err(4) };
        let failure = publish_stage(Err(5u8),true,emit);
        let none = publish_stage(Ok(()),false,emit);
        let sent = publish_stage(Ok(()),true,emit);
        assert(failure==Err::<(),u8>(5));
        assert(none==Ok::<(),u8>(()));
        assert(sent==Err::<(),u8>(4));
    }

    fn command_failures_block_stage_and_log_execution() {
        use policy::cargo_commands::*;
        let ok=|| -> (r:Result<(),u8>) ensures r==Ok(()) { Ok(()) };
        let denied=|| -> (r:Result<(),u8>) ensures r==Err(3u8) { Err(3u8) };
        let absent=|| -> (code:u8) ensures code==4u8 { 4u8 };
        let missing=begin_mode(true,false,ok,||Ok(true),absent);
        let rejected=begin_mode(true,true,denied,||Ok(true),||4u8);
        let blocked=with_log(false,||5u8);
        assert(missing==Err::<bool,u8>(4));
        assert(rejected==Err::<bool,u8>(3));
        assert(blocked==Err::<u8,&str>("chrono-diagnostics did not open the CLI log"));
        let plan=build_steps(2,true);
        assert(plan.len()==6 && plan@[3]==BuildStep::Install(0) && plan@[4]==BuildStep::Install(1));
        assert(plan@[5] is Stage);
        let selection=log_host(4,"host","install");
        assert(selection==Some((0usize,"install")));
        proof {reveal_strlit("verify");reveal_strlit("install");}
        let verification=|| -> (r:Result<u8,u8>) ensures r==Err(2u8) { Err(2u8) };
        let failed=shared_command("verify",||Ok(1u8),verification,||3u8);
        assert(failed==Err::<u8,u8>(2));
    }

    fn rustup_seed_preserves_copy_and_publication_outcomes() {
        use policy::rustup_archives::rustup_seed::publish_seed;

        let cross_device = 18i32;
        let forbidden = || -> (r: Result<(), u8>) requires false, { Ok(()) };
        let success = || -> (r: Result<(), u8>) ensures r == Ok(()) { Ok(()) };
        let copy_failure = || -> (r: Result<(), u8>) ensures r == Err(21u8) { Err(21) };
        let rename_failure = || -> (r: Result<(), u8>) ensures r == Err(22u8) { Err(22) };

        let linked = publish_seed(Ok(()), cross_device, forbidden, success);
        assert(linked == Ok::<(), u8>(()));

        let cross_device_failure = Err((Some(cross_device), 23u8));
        let copied = publish_seed(cross_device_failure, cross_device, success, success);
        assert(copied == Ok::<(), u8>(()));
        let failed_copy = publish_seed(cross_device_failure, cross_device, copy_failure, forbidden);
        assert(failed_copy == Err::<(), u8>(21));
        let failed_rename = publish_seed(cross_device_failure, cross_device, success, rename_failure);
        assert(failed_rename == Err::<(), u8>(22));

        let denied = publish_seed(Err((Some(13i32), 24u8)), cross_device, forbidden, forbidden);
        assert(denied == Err::<(), u8>(24));
        let unclassified = publish_seed(Err((None, 25u8)), cross_device, forbidden, forbidden);
        assert(unclassified == Err::<(), u8>(25));
    }

    fn rustup_manifest_and_archive_admission_keep_the_first_rejection() {
        use policy::rustup_archives::{admit_archive, admit_manifest, ArchiveError, ArchiveMetadata};
        proof {
            reveal_strlit("1");
            reveal_strlit("2");
        }

        let no_probe = || -> (out: Option<u8>) requires false, { None };
        let no_target_probe = || -> (out: Option<(bool, u8)>) requires false, { None };
        let absent_profile = || -> (out: Option<u8>) ensures out.is_none() { None };
        let profile = || -> (out: Option<u8>) ensures out == Some(7u8) { Some(7) };
        let unavailable = || -> (out: Option<(bool, u8)>) ensures out == Some((false, 9u8)) {
            Some((false, 9))
        };
        let old = admit_manifest("1", no_probe, no_target_probe);
        assert(old == Err::<(u8, u8), &str>("unsupported Rust distribution manifest version"));
        let missing = admit_manifest("2", absent_profile, no_target_probe);
        assert(missing == Err::<(u8, u8), &str>("missing official minimal profile"));
        let unavailable_target = admit_manifest("2", profile, unavailable);
        assert(unavailable_target == Err::<(u8, u8), &str>("missing official native Rust target"));

        let unavailable_archive = admit_archive(Some(ArchiveMetadata {
            available: false, digest: None, url: None,
        }));
        assert(unavailable_archive matches Err(ArchiveError::Package));
        let missing_checksum = admit_archive(Some(ArchiveMetadata {
            available: true, digest: None, url: None,
        }));
        assert(missing_checksum matches Err(ArchiveError::Checksum));
        let missing_url = admit_archive(Some(ArchiveMetadata {
            available: true, digest: Some("malformed"), url: None,
        }));
        assert(missing_url matches Err(ArchiveError::Url));
    }

    fn rustup_profile_retains_matching_rows_in_profile_order() {
        use policy::rustup_archives::{first_row, profile_prefix, select_components, Component};
        broadcast use vstd::array::group_array_axioms;
        proof {
            reveal_strlit("rustc");
            reveal_strlit("cargo");
            reveal_strlit("absent");
            reveal_strlit("native");
            reveal_strlit("foreign");
            reveal_strlit("*");
        }
        let profile = ["cargo".to_string(), "absent".to_string(), "rustc".to_string()];
        let absent = ["absent".to_string()];
        let components = [
            Component { pkg: "rustc".to_string(), target: "foreign".to_string() },
            Component { pkg: "rustc".to_string(), target: "native".to_string() },
            Component { pkg: "rustc".to_string(), target: "*".to_string() },
        ];
        let extensions = [
            Component { pkg: "rustc".to_string(), target: "*".to_string() },
            Component { pkg: "cargo".to_string(), target: "*".to_string() },
        ];
        proof {
            reveal_with_fuel(first_row, 5);
            reveal_with_fuel(profile_prefix, 5);
            assert(profile_prefix(profile@, components@, extensions@, "native"@, 3)
                =~= seq![extensions@[1], components@[1]]);
            assert(profile_prefix(absent@, components@, extensions@, "native"@, 1).len() == 0);
        }
        let rows = select_components(&profile, &components, &extensions, "native");
        assert(rows matches Ok(selected) && selected@.len() == 2
            && selected@[0].pkg@ == "cargo"@ && selected@[1].target@ == "native"@);
        let empty = select_components(&absent, &components, &extensions, "native");
        assert(empty matches Err(reason) && reason@ == "empty official native Rust profile"@);
    }

    fn rustup_archive_item_stops_before_later_effects() {
        use policy::rustup_archives::stage_admitted;
        let no_download = |_: &str, _: &str| -> (out: Result<u8, u8>) requires false, { Ok(0) };
        let no_seed = |_: u8| -> (out: Result<u8, u8>) requires false, { Ok(0) };
        let bad_download = |_: &str, _: &str| -> (out: Result<u8, u8>) ensures out == Err(47u8) {
            Err(47)
        };
        let downloaded = |_: &str, _: &str| -> (out: Result<u8, u8>) ensures out == Ok(8u8) {
            Ok(8)
        };
        let bad_seed = |archive: u8| -> (out: Result<u8, u8>)
            requires archive == 8u8,
            ensures out == Err(48u8),
        { Err(48) };
        let seeded = |archive: u8| -> (out: Result<u8, u8>)
            requires archive == 8u8,
            ensures out == Ok(archive),
        { Ok(archive) };
        let rejected = stage_admitted(Err(41u8), no_download, no_seed);
        let failed_download = stage_admitted(Ok(("digest", "url")), bad_download, no_seed);
        let failed_seed = stage_admitted(Ok(("digest", "url")), downloaded, bad_seed);
        let published = stage_admitted(Ok(("digest", "url")), downloaded, seeded);
        assert(rejected == Err::<u8, u8>(41));
        assert(failed_download == Err::<u8, u8>(47));
        assert(failed_seed == Err::<u8, u8>(48));
        assert(published == Ok::<u8, u8>(8));
    }

    struct RustupArchiveSteps {
        visited: Vec<usize>,
    }

    impl policy::construction::ConstructionSteps<u8> for RustupArchiveSteps {
        closed spec fn trace(&self) -> Seq<(usize, Result<(), u8>)> {
            Seq::new(self.visited@.len(), |i: int|
                (self.visited@[i], if self.visited@[i] == 1 { Err(47u8) } else { Ok(()) }))
        }

        fn run(&mut self, index: usize) -> (out: Result<(), u8>) {
            let ghost before = self.trace();
            self.visited.push(index);
            let outcome = if index == 1 { Err(47u8) } else { Ok(()) };
            assert(self.trace() =~= before.push((index, outcome)));
            outcome
        }
    }

    fn rustup_archive_order_stops_at_the_failed_item() {
        use policy::construction::{completed_prefix, execute_ordered, ConstructionSteps};
        let mut steps = RustupArchiveSteps { visited: Vec::new() };
        let ghost before = steps.trace();
        let result = execute_ordered(3, &mut steps);
        proof {
            let trace = steps.trace();
            assert(before.len() == 0);
            assert(trace.len() == steps.visited@.len());
            let first = before.len() as int;
            let second = first + 1;
            if result.is_ok() {
                assert(trace.len() == 3 && completed_prefix(before, trace, 3));
                assert(trace[second].0 == 1 && trace[second].1.is_ok());
                assert(trace[1].1 == Err::<(), u8>(47));
            } else {
                assert(0 < trace.len() <= 3);
                if trace.len() == 1 {
                    assert(trace[0].0 == 0 && trace[0].1 == result);
                    assert(trace[0].1 == Ok::<(), u8>(()));
                } else if trace.len() == 3 {
                    assert(completed_prefix(before, trace, 2));
                    assert(trace[second].0 == 1 && trace[second].1.is_ok());
                    assert(trace[1].1 == Err::<(), u8>(47));
                }
            }
            assert(trace.len() == 2 && completed_prefix(before, trace, 1));
            assert(completed_prefix(before, trace, 1) ==> trace[first].0 == 0) by {
                assert(0 <= (first - before.len() as int) < 1);
                assert(trace[before.len() as int + 0int].0 == 0);
            }
            assert(trace[first].0 == 0);
            assert(trace.last().0 == 1);
            assert(steps.visited@[0] == 0 && steps.visited@[1] == 1);
        }
        assert(result == Err::<(), u8>(47));
        assert(steps.visited@ =~= seq![0usize, 1usize]);
    }

    fn cargo_root_collection_and_replay_have_distinct_entry_points() {
        use policy::cargo_commands::cargo_command;
        let report = cargo_command("collect-cargo-proof");
        let original = cargo_command("collect-cargo-proof-original");
        let replay = cargo_command("validate-cargo-proof-originals");
        let unknown = cargo_command("collect");
        assert(report is Report);
        assert(original is Original);
        assert(replay is Replay);
        proof {
            reveal_strlit("collect"); reveal_strlit("collect-cargo-proof");
        reveal_strlit("collect-cargo-proof-original"); reveal_strlit("validate-cargo-proof-originals");
            assert("collect"@.len() == 7);
            assert("collect-cargo-proof"@.len() != 7);
            assert("collect-cargo-proof-original"@.len() != 7);
            assert("validate-cargo-proof-originals"@.len() != 7);
            assert(unknown is Other);
        }
    }
}

// Cargo builds this same release obligation as an executable for the publishing workflow.
mod release_observation {
    #[cfg(not(verus_keep_ghost))]
    use vstd::prelude::verus;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    verus! {
    pub fn workflow() -> (source: &'static str) {
        include_str!("../../../.github/workflows/release.yml")
    }

    pub fn diagnostic() -> (value: &'static str)
        ensures value@ == "unknown native bootstrap command or arguments"@,
    { "unknown native bootstrap command or arguments" }

    pub fn accepts(exit: i32, version_ok: bool, error_matches: bool) -> (accepted: bool)
        ensures accepted == (exit == 1 && version_ok && error_matches),
    {
        exit == 1 && version_ok && error_matches
    }
    }

    #[cfg(all(test, not(verus_keep_ghost)))]
    #[test]
    fn release_build_runs_the_observer_before_uploading_its_outputs() {
        let workflow: serde_yaml::Value = serde_yaml::from_str(workflow()).unwrap();
        let steps = workflow["jobs"]["build"]["steps"].as_sequence().unwrap();
        let upload = steps
            .iter()
            .position(|step| {
                step["uses"]
                    .as_str()
                    .is_some_and(|action| action.starts_with("actions/upload-artifact@"))
            })
            .expect("release asset upload");
        let observer = "cargo run --quiet --release --locked --manifest-path crates/host-bootstrap-tests/Cargo.toml --example release_observation -- --build";
        assert!(
            steps[..upload].iter().any(|step| {
                step["run"]
                    .as_str()
                    .is_some_and(|script| script.lines().any(|line| line.trim() == observer))
                    && step["if"].is_null()
                    && step["continue-on-error"].is_null()
            }),
            "run the release observer on each platform before publishing its outputs"
        );
    }

    #[cfg(not(verus_keep_ghost))]
    fn matching_lines(mode: &str, pattern: &str, path: &str) -> Result<bool, String> {
        use std::io::Write;
        let bytes = std::fs::read(path).map_err(|e| e.to_string())?;
        let mut found = false;
        let mut out = std::io::stdout().lock();
        for line in bytes.split(|b| *b == 10) {
            if if mode == "-Fx" {
                line == pattern.as_bytes()
            } else {
                line.windows(pattern.len())
                    .any(|part| part == pattern.as_bytes())
            } {
                out.write_all(line)
                    .and_then(|_| out.write_all(b"\n"))
                    .map_err(|e| e.to_string())?;
                found = true;
            }
        }
        Ok(found)
    }

    #[cfg(not(verus_keep_ghost))]
    pub(super) fn evaluate_observations() -> Result<(), String> {
        let arguments: Vec<_> = std::env::args().skip(1).collect();
        if arguments == ["--build"] {
            return release_build::build().map_err(|e| e.to_string());
        }
        observe(&arguments)
    }

    #[cfg(not(verus_keep_ghost))]
    fn observe(arguments: &[String]) -> Result<(), String> {
        let [exit, version, expected_version, error_file] = arguments else {
            return Err(
                "usage: release_observation EXIT VERSION EXPECTED_VERSION ERROR_FILE".into(),
            );
        };
        let exit = exit.parse::<i32>().map_err(|e| e.to_string())?;
        let version_ok = super::policy::artifact_identity::equal_text(version, expected_version);
        let error_matches = matching_lines("-F", diagnostic(), error_file)?;
        let admitted = accepts(exit, version_ok, error_matches);
        if admitted {
            Ok(())
        } else {
            Err(format!("unexpected release observation for {arguments:?}"))
        }
    }

    #[cfg(not(verus_keep_ghost))]
    mod release_build {
        use std::{
            env, fs,
            io::Write,
            path::{Path, PathBuf},
            process::Command,
        };
        type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
        type Run<'a> = dyn FnMut(&mut Command, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>)> + 'a;
        fn exercise(binary: &Path, temp: &Path, tag: &str, run: &mut Run<'_>) -> Result<()> {
            let mut cmd = Command::new(binary);
            cmd.arg("--version");
            let (code, stdout, stderr) = run(&mut cmd, b"")?;
            let version = std::str::from_utf8(&stdout)?
                .trim_end_matches('\n')
                .to_string();
            std::io::stderr().write_all(&stderr)?;
            if code != 0 {
                return Err(format!("{cmd:?} exited {code}").into());
            }
            let mut cmd = Command::new(binary);
            cmd.arg("--invalid");
            let (code, stdout, stderr) = run(&mut cmd, b"")?;
            fs::write(temp.join("out"), stdout)?;
            fs::write(temp.join("error"), &stderr)?;
            let core = tag
                .strip_prefix('v')
                .unwrap_or(tag)
                .split('-')
                .next()
                .unwrap();
            let path = |file: &str| {
                temp.join(file)
                    .into_os_string()
                    .into_string()
                    .map_err(|_| "release path must be UTF-8")
            };
            super::observe(&[
                code.to_string(),
                version,
                format!("chrono-host-bootstrap {core}"),
                path("error")?,
            ])?;
            Ok(())
        }

        pub(super) fn build() -> Result<()> {
            let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
            let root = PathBuf::from(env::var("CARGO_TARGET_DIR")?).join("release");
            let binary = root.join("chrono-host-bootstrap");
            exercise(
                &binary,
                &temp,
                &env::var("GITHUB_REF_NAME")?,
                &mut |cmd, _| {
                    let out = cmd.output()?;
                    Ok((
                        out.status.code().ok_or("child terminated by signal")?,
                        out.stdout,
                        out.stderr,
                    ))
                },
            )?;
            let dist = temp.join("dist");
            fs::create_dir(&dist)?;
            let platform = env::var("PLATFORM")?;
            fs::copy(
                binary,
                dist.join(format!("chrono-host-bootstrap-{platform}")),
            )?;
            let maintenance = root.join("chrono-native-maintain");
            let status = Command::new(&maintenance).arg("1_0").status()?;
            if !status.success() {
                return Err(format!("maintenance failed with {status}").into());
            }
            fs::copy(
                maintenance,
                dist.join(format!("chrono-native-maintain-{platform}")),
            )?;
            Ok(())
        }

        #[test]
        fn release_calls_use_the_actual_sample_and_check_outputs() -> Result<()> {
            let owner = tempfile::tempdir()?;
            let temp = owner.path();
            let binary = Path::new("/release/program");
            let mut calls = 0;
            let mut mock = |cmd: &mut Command, input: &[u8]| -> Result<_> {
                calls += 1;
                assert_eq!(cmd.get_program(), binary);
                match calls {
                    1 => {
                        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--version"]);
                        assert_eq!(input, b"");
                        Ok((0, b"chrono-host-bootstrap 1.2.3\n".to_vec(), b"".to_vec()))
                    }
                    2 => {
                        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--invalid"]);
                        assert_eq!(input, b"");
                        Ok((
                            1,
                            b"".to_vec(),
                            b"unknown native bootstrap command or arguments\n".to_vec(),
                        ))
                    }
                    _ => panic!("unexpected release process"),
                }
            };
            exercise(binary, temp, "v1.2.3-rc.1", &mut mock)?;
            assert_eq!(calls, 2);
            let mut failed = 0;
            let result = exercise(binary, temp, "v1.2.3-rc.1", &mut |_, _| {
                failed += 1;
                Ok((7, Vec::new(), Vec::new()))
            });
            assert!(result.is_err());
            assert_eq!(failed, 1);
            Ok(())
        }
    }
}

#[cfg(all(not(verus_keep_ghost), not(test)))]
fn main() -> Result<(), String> {
    release_observation::evaluate_observations()
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn version_query_handles_open_and_closed_stdout() {
    use std::process::{Command, Stdio};

    let root = tempfile::tempdir().unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"));
    command
        .arg("--version")
        .current_dir(root.path())
        .env_clear();
    let normal = command.output().unwrap();
    assert_eq!(normal.status.code(), Some(0), "{:?}", normal.stderr);
    assert_eq!(
        normal.stdout,
        concat!("chrono-host-bootstrap ", env!("CARGO_PKG_VERSION"), "\n").as_bytes()
    );
    assert!(normal.stderr.is_empty());

    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let closed = command.stdout(Stdio::from(writer)).output().unwrap();
    let diagnostic = String::from_utf8(closed.stderr).unwrap();
    assert_eq!(closed.status.code(), Some(1), "{diagnostic}");
    assert_eq!(
        diagnostic,
        format!("E_BOOTSTRAP: {}\n", std::io::Error::from_raw_os_error(32))
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn version_query_joins_diagnostics_after_stdout_failure() {
    use std::{
        fs,
        os::unix::fs::symlink,
        process::{Command, Stdio},
    };

    let root = tempfile::tempdir().unwrap();
    fs::create_dir(root.path().join(".chrono-harness")).unwrap();
    fs::write(root.path().join(".chrono-harness/logging.json"), b"{}").unwrap();
    symlink(
        env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool"),
        root.path().join("chrono-diagnostics"),
    )
    .unwrap();
    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let closed = Command::new(env!("CARGO_BIN_EXE_chrono-test-bootstrap-cli"))
        .arg("--version")
        .current_dir(root.path())
        .env_clear()
        .env("PATH", root.path())
        .stdout(Stdio::from(writer))
        .output()
        .unwrap();
    let diagnostic = format!("E_BOOTSTRAP: {}", std::io::Error::from_raw_os_error(32));
    let actual = String::from_utf8(closed.stderr).unwrap();
    assert_eq!(closed.status.code(), Some(1), "{actual}");
    assert_eq!(actual, format!("{diagnostic}\n"));
    assert_eq!(
        fs::read_to_string(root.path().join("completed")).unwrap(),
        format!(
            "{}\n{}\n",
            serde_json::json!({"diagnostic": diagnostic}),
            serde_json::json!({"exit_code": 1})
        )
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn registration_failures_keep_the_first_diagnostic_and_strip_one_lf() {
    use chrono_host_bootstrap::execution::read_methods;
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};
    for (stderr, expected) in [
        (b"".as_slice(), "registration query failed: exit status: 17"),
        (b"\n", ""),
        (b"\n\n", "\n"),
        ("issue λ\r\n".as_bytes(), "issue λ\r"),
        (b"problem", "problem"),
        (
            &[0xff, b'\n'],
            "invalid utf-8 sequence of 1 bytes from index 0",
        ),
    ] {
        let error = read_methods(b"registry", |_, _, _, _| {
            Ok(Output {
                status: ExitStatus::from_raw(17 << 8),
                stdout: b"{".to_vec(),
                stderr: stderr.to_vec(),
            })
        })
        .unwrap_err();
        assert_eq!(error, expected);
    }
}

#[cfg(verus_keep_ghost)]
use policy::registered_methods::diagnostic_length;

verus! {

#[cfg(verus_keep_ghost)]
fn registration_keeps_every_byte_except_one_final_lf(bytes: &[u8]) {
    let length = diagnostic_length(bytes);
    proof {
        if bytes@.len() == 0 {
            assert(length == 0);
        } else if bytes@[bytes@.len() - 1] == 10 {
            assert(length + 1 == bytes@.len());
        } else {
            assert(length == bytes@.len());
        }
    }
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn release_accepts_the_expected_observations_only() {
    let accepted = release_observation::accepts(1, true, true);
    assert(accepted);
    let refused_1 = release_observation::accepts(2, true, true);
    assert(!refused_1);
    let refused_2 = release_observation::accepts(1, false, true);
    assert(!refused_2);
    let refused_3 = release_observation::accepts(1, true, false);
    assert(!refused_3);
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn compiler_exit_and_writer_choose_the_original_stream() {
    use policy::{CompilerError, compiler_output};
    let normal = compiler_output::<u8>(true, vec![41u8], vec![98u8], Ok(()));
    let withheld = compiler_output(true, vec![41u8], vec![98u8], Err(17u8));
    let status = compiler_output(false, vec![41u8], vec![], Err(17u8));
    let diagnostic = compiler_output(false, vec![41u8], vec![255u8], Err(17u8));
    let original = match normal { Ok(bytes) => bytes.len() == 1 && bytes[0] == 41, _ => false };
    let write_first = matches!(withheld, Err(CompilerError::Write(17)));
    let code_first = matches!(status, Err(CompilerError::Status));
    let bytes_first = match diagnostic {
        Err(CompilerError::Diagnostic(bytes)) => bytes.len() == 1 && bytes[0] == 255,
        _ => false,
    };
    expect(original && write_first && code_first && bytes_first);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn native_shell_exit_preserves_normal_codes_and_maps_signals() {
    use policy::native_policy::shell_exit;
    expect(shell_exit(Some(0), None) == 0);
    expect(shell_exit(Some(42), Some(15)) == 42);
    expect(shell_exit(Some(255), None) == 255);
    expect(shell_exit(None, Some(9)) == 137);
    expect(shell_exit(None, Some(15)) == 143);
    expect(shell_exit(None, Some(127)) == 255);
    expect(shell_exit(None, None) == 1);
    expect(shell_exit(None, Some(0)) == 1);
    expect(shell_exit(Some(-1), None) == 1);
    expect(shell_exit(Some(256), None) == 1);
    expect(shell_exit(None, Some(128)) == 1);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn native_directory_decisions_require_time_identity_and_exclusive_use() {
    use policy::native_policy::*;
    expect(candidate(true,false));
    expect(!candidate(true,true));
    expect(!candidate(false,false));
    expect(time_ready(None,None));
    expect(!temporary_idle(None, 1));
    expect(!temporary_idle(Some(21599), 1));
    expect(temporary_idle(Some(21600), 1));
    expect(!temporary_idle(Some(86399), 86400));
    expect(temporary_idle(Some(86400), 86400));
    expect(!time_ready(Some(8),None));
    expect(!time_ready(Some(0),Some(8)));
    expect(!time_ready(Some(8),Some(7)));
    expect(time_ready(Some(8),Some(8)));
    expect(time_ready(Some(8),Some(9)));
    expect(marker_owned(true,false,false));
    expect(marker_owned(false,true,false));
    expect(marker_owned(false,false,true));
    expect(!marker_owned(false,false,false));
    expect(removable(true,true,true));
    expect(!removable(false,true,true));
    expect(!removable(true,false,true));
    expect(!removable(true,true,false));
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn install_uses_an_available_manager_and_rejects_storage_in_checkout() {
    let present = policy::ci_manager(true, false);
    let hosted = policy::ci_manager(false, true);
    let local = policy::ci_manager(false, false);
    let bad = policy::ci_storage(true);
    let good = policy::ci_storage(false);
    assert(present@ == "existing"@ && hosted@ == "platform"@ && local@ == "unavailable"@);
    assert(bad@ == "reject"@ && good@ == "accept"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn install_selects_exact_platforms_and_preserves_declared_link_behavior() {
    proof {
        reveal_strlit("Darwin/arm64"); reveal_strlit("Linux/x86_64"); reveal_strlit("other");
        assert("Darwin/arm64"@[0] != "Linux/x86_64"@[0]);
        assert("other"@.len() != "Darwin/arm64"@.len() && "other"@.len() != "Linux/x86_64"@.len());
    }
    let darwin = policy::ci_mise_asset("Darwin/arm64");
    let linux = policy::ci_mise_asset("Linux/x86_64");
    let other = policy::ci_mise_asset("other");
    let keep = policy::ci_link(true, true);
    let replace = policy::ci_link(true, false);
    let create = policy::ci_link(false, false);
    assert(darwin.unwrap()@ == "macos-arm64"@ && linux.unwrap()@ == "linux-x64"@ && other.is_none());
    assert(keep@ == "keep"@ && create@ == "create"@ && replace@ == "replace"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn archive_selection_retains_errors_and_rechecks_both_digests() {
    broadcast use vstd::array::group_array_axioms;
    let expected = [48u8; 64];
    let mut other = [48u8; 64];
    other[63] = 49;
    proof {
        assert forall|i: int| 0 <= i < expected@.len()
            implies policy::hash_byte(expected@[i]) by { assert(expected@[i] == 48); }
        assert(expected@[63] != other@[63]);
    }
    let hit = archive_policy::cached_archive::<u8>(Ok(Some(&expected)), &expected);
    let stale = archive_policy::cached_archive::<u8>(Ok(Some(&other)), &expected);
    let absent = archive_policy::cached_archive::<u8>(Ok(None), &expected);
    let unreadable = archive_policy::cached_archive::<u8>(Err(19), &expected);
    let valid = archive_policy::check_download(&expected, &expected);
    let invalid = archive_policy::check_download(&other, &expected);
    expect(matches!(hit, Ok(true)) && matches!(stale, Ok(false))
        && matches!(absent, Ok(false)) && matches!(unreadable, Err(19)));
    expect(valid.is_ok() && invalid.is_err());
    let https = [104u8, 116, 116, 112, 115, 58, 47, 47];
    let http = [104u8, 116, 116, 112, 58, 47, 47];
    let secure = archive_policy::valid_declaration(&expected, &https, &https);
    let plain = archive_policy::valid_declaration(&expected, &http, &https);
    let bad_sum = archive_policy::valid_declaration(&http, &https, &https);
    expect(secure && !plain && !bad_sum);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn official_profile_accepts_only_matching_packages_and_targets() {
    use policy::rustup_archives::{native_target, pinned_minimal, profile_component};
    proof {
        reveal_strlit("linux-x64");
        reveal_strlit("macos-arm64");
        reveal_strlit("other");
        reveal_strlit("rustc");
        reveal_strlit("rust-std");
        reveal_strlit("*");
    }
    let linux = native_target("linux-x64");
    let mac = native_target("macos-arm64");
    let unknown = native_target("other");
    let same = profile_component("rustc", "linux-x64", "rustc", "linux-x64");
    let wildcard = profile_component("rustc", "*", "rustc", "linux-x64");
    let different_target = profile_component("rustc", "macos-arm64", "rustc", "linux-x64");
    let different_package = profile_component("rustc", "*", "rust-std", "linux-x64");
    let unpinned = pinned_minimal(&[], "stable", "stable", "minimal");
    expect(linux.is_some() && mac.is_some() && unknown.is_none());
    expect(same && wildcard && !different_target && !different_package && !unpinned);
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn rustup_seed_links_or_copies_and_preserves_the_old_target_on_failure() {
    use rustup_seed::seed_archive;
    use std::{fs, io, os::unix::fs::MetadataExt};

    let root = tempfile::tempdir().unwrap();
    let source = root.path().join("cached-archive");
    let downloads = root.path().join("downloads");
    let target = downloads.join("digest");
    fs::write(&source, b"verified archive").unwrap();
    fs::create_dir(&downloads).unwrap();
    fs::write(&target, b"old archive").unwrap();
    let source_inode = fs::metadata(&source).unwrap().ino();

    seed_archive(&source, &downloads, "digest", |source, stage| {
        assert_eq!(stage.parent().unwrap().parent(), Some(downloads.as_path()));
        fs::hard_link(source, stage)
    })
    .unwrap();
    assert_eq!(fs::read(&target).unwrap(), b"verified archive");
    assert_eq!(fs::metadata(&target).unwrap().ino(), source_inode);
    assert_eq!(fs::read_dir(&downloads).unwrap().count(), 1);

    seed_archive(&source, &downloads, "digest", |_, _| {
        Err(io::Error::from_raw_os_error(libc::EXDEV))
    })
    .unwrap();
    assert_eq!(fs::read(&target).unwrap(), b"verified archive");
    assert_ne!(fs::metadata(&target).unwrap().ino(), source_inode);
    assert_eq!(fs::read_dir(&downloads).unwrap().count(), 1);
    fs::write(&target, b"old archive").unwrap();

    let denied = seed_archive(&source, &downloads, "digest", |_, _| {
        Err(io::Error::from_raw_os_error(libc::EACCES))
    })
    .unwrap_err();
    assert_eq!(
        denied.to_string(),
        io::Error::from_raw_os_error(libc::EACCES).to_string()
    );
    assert_eq!(fs::read(&target).unwrap(), b"old archive");
    assert_eq!(fs::read_dir(&downloads).unwrap().count(), 1);

    let missing = root.path().join("missing-archive");
    let copy = seed_archive(&missing, &downloads, "digest", |_, _| {
        Err(io::Error::from_raw_os_error(libc::EXDEV))
    })
    .unwrap_err();
    assert_eq!(
        copy.to_string(),
        io::Error::from_raw_os_error(libc::ENOENT).to_string()
    );
    assert_eq!(fs::read(&target).unwrap(), b"old archive");
    assert_eq!(fs::read_dir(&downloads).unwrap().count(), 1);

    let directory_source = root.path().join("archive-directory");
    fs::create_dir(&directory_source).unwrap();
    let (copy_error, missing_stage_error) = {
        let probe = tempfile::tempdir_in(&downloads).unwrap();
        let stage = probe.path().join("archive");
        let copy_error = fs::copy(&directory_source, &stage).unwrap_err();
        assert!(!stage.exists());
        let missing_stage_error = fs::rename(&stage, &target).unwrap_err();
        (copy_error, missing_stage_error)
    };
    assert_ne!(copy_error.to_string(), missing_stage_error.to_string());
    let copy = seed_archive(&directory_source, &downloads, "digest", |_, _| {
        Err(io::Error::from_raw_os_error(libc::EXDEV))
    })
    .unwrap_err();
    assert_eq!(copy.to_string(), copy_error.to_string());
    assert_eq!(fs::read(&target).unwrap(), b"old archive");
    assert_eq!(fs::read_dir(&downloads).unwrap().count(), 1);

    fs::remove_file(&target).unwrap();
    fs::create_dir(&target).unwrap();
    let marker = target.join("existing");
    fs::write(&marker, b"old archive").unwrap();
    let rename_error = fs::rename(&source, &target).unwrap_err();
    let publish = seed_archive(&source, &downloads, "digest", |_, _| {
        Err(io::Error::from_raw_os_error(libc::EXDEV))
    })
    .unwrap_err();
    assert_eq!(publish.to_string(), rename_error.to_string());
    assert_eq!(fs::read(&marker).unwrap(), b"old archive");
    assert_eq!(fs::read(&source).unwrap(), b"verified archive");
    assert_eq!(fs::read_dir(&downloads).unwrap().count(), 1);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn archive_reuse_requires_the_complete_declared_digest() {
    broadcast use vstd::array::group_array_axioms;
    let zeros = [48u8; 64];
    let mut changed = [48u8; 64];
    changed[63] = 49;
    let short = [48u8; 63];
    let upper = [65u8; 64];
    proof {
        assert forall|i: int| 0 <= i < zeros@.len()
            implies policy::hash_byte(zeros@[i]) by { assert(zeros@[i] == 48); }
        assert(changed@[63] != zeros@[63]);
        assert(upper@[0] == 65);
    }
    let hit = policy::archive_matches(&zeros, &zeros);
    let corrupt = policy::archive_matches(&changed, &zeros);
    let partial = policy::archive_matches(&short, &zeros);
    let invalid_length = policy::archive_matches(&short, &short);
    let invalid_hex = policy::archive_matches(&upper, &upper);
    expect(hit && !corrupt && !partial && !invalid_length && !invalid_hex);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn startup_names_modes_and_headers_use_exact_boundaries() {
    proof {
        reveal_strlit("chrono-host-startup/v1"); reveal_strlit("other");
        assert("chrono-host-startup/v1"@.len() != "other"@.len());
    }
    let schema = policy::startup_schema("chrono-host-startup/v1", "chrono-host-startup/v1");
    let changed = policy::startup_schema("other", "chrono-host-startup/v1");
    let empty = policy::startup_name(&[]);
    let allowed = policy::startup_name(&[65u8, 90, 97, 122, 48, 57, 95, 45]);
    let slash = policy::startup_name(&[65u8, 47]);
    let unicode = policy::startup_name(&[195u8, 169]);
    let nul = policy::startup_name(&[0u8]);
    let newline = policy::startup_name(&[10u8]);
    expect(schema && !changed && !empty && allowed && !slash && !unicode && !nul && !newline);
    let executable = policy::startup_mode(493);
    let lowest = policy::startup_mode(1);
    let highest = policy::startup_mode(511);
    let data_file = policy::startup_mode(420);
    let zero = policy::startup_mode(0);
    let special = policy::startup_mode(512);
    let maximum = policy::startup_mode(4294967295u32);
    expect(executable && lowest && highest && data_file && !zero && !special && !maximum);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn original_headers_require_success_identity_and_no_import_or_error() {
    proof {
        reveal_strlit("chrono-bootstrap-result/v1"); reveal_strlit("bad");
        reveal_strlit("config"); reveal_strlit("other");
        assert("config"@.len() != "other"@.len());
        assert("chrono-bootstrap-result/v1"@.len() != "bad"@.len());
    }
    let good = policy::original_header("chrono-bootstrap-result/v1", true, "config", "config", true, false, false);
    let schema = policy::original_header("bad", true, "config", "config", true, false, false);
    let failed = policy::original_header("chrono-bootstrap-result/v1", false, "config", "config", true, false, false);
    let config = policy::original_header("chrono-bootstrap-result/v1", true, "other", "config", true, false, false);
    let host = policy::original_header("chrono-bootstrap-result/v1", true, "config", "config", false, false, false);
    let imported = policy::original_header("chrono-bootstrap-result/v1", true, "config", "config", true, true, false);
    let error = policy::original_header("chrono-bootstrap-result/v1", true, "config", "config", true, false, true);
    expect(good && !schema && !failed && !config && !host && !imported && !error);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn original_operations_and_streams_compare_exact_fields_and_terminal_status() {
    proof {
        reveal_strlit("cargo"); reveal_strlit("rustc"); reveal_strlit("arg"); reveal_strlit("changed");
        reveal_strlit("host"); reveal_strlit("elsewhere"); reveal_strlit("hash"); reveal_strlit("different");
        assert("cargo"@[0] != "rustc"@[0]);
        assert("arg"@.len() != "changed"@.len());
        assert("host"@.len() != "elsewhere"@.len());
        assert("hash"@.len() != "different"@.len());
    }
    let mut argv = Vec::new(); argv.push("arg".to_string());
    let mut other = Vec::new(); other.push("changed".to_string());
    let empty: Vec<String> = Vec::new();
    proof {
        assert(policy::same_name_list(argv@, argv@));
        assert(argv@[0]@.len() == 3 && other@[0]@.len() == 7);
        assert(!policy::same_name_list(argv@, other@));
        assert(argv@.len() == 1 && empty@.len() == 0);
    }
    let good = policy::operation_record_matches("cargo", "cargo", &argv, &argv, "host", "host", 1, 0);
    let maximum = policy::operation_record_matches("cargo", "cargo", &argv, &argv, "host", "host", 4294967295u32, 0);
    let tool = policy::operation_record_matches("rustc", "cargo", &argv, &argv, "host", "host", 1, 0);
    let argument = policy::operation_record_matches("cargo", "cargo", &other, &argv, "host", "host", 1, 0);
    let missing = policy::operation_record_matches("cargo", "cargo", &empty, &argv, "host", "host", 1, 0);
    let cwd = policy::operation_record_matches("cargo", "cargo", &argv, &argv, "elsewhere", "host", 1, 0);
    let pid = policy::operation_record_matches("cargo", "cargo", &argv, &argv, "host", "host", 0, 0);
    let failed = policy::operation_record_matches("cargo", "cargo", &argv, &argv, "host", "host", 1, 17);
    let signal = policy::operation_record_matches("cargo", "cargo", &argv, &argv, "host", "host", 1, -9);
    let stream = policy::stream_matches("hash", "hash", 0, 0);
    let large = policy::stream_matches("hash", "hash", 18446744073709551615u64, 18446744073709551615u64);
    let digest = policy::stream_matches("different", "hash", 0, 0);
    let size = policy::stream_matches("hash", "hash", 1, 0);
    expect(good && maximum && !tool && !argument && !missing && !cwd && !pid && !failed && !signal);
    expect(stream && large && !digest && !size);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn original_source_requires_both_exact_clean_observations_and_exposed_identity() {
    proof { reveal_strlit("c"); reveal_strlit("cc"); reveal_strlit("t"); reveal_strlit("tt"); }
    let expected = source_observation("c", "t", false, None);
    let clean = policy::source_identity(source_observation("c", "t", false, None), source_observation("c", "t", false, None));
    let good = policy::original_source(&clean, &expected);
    expect(good);
    let changed = policy::source_identity(source_observation("c", "t", false, None), source_observation("cc", "tt", false, None));
    proof {
        assert(changed.before.commit.unwrap()@.len() == 1);
        assert(changed.after.commit.unwrap()@.len() == 2);
        assert(!policy::source_observations_same(&changed.before, &changed.after));
    }
    let drift = policy::original_source(&changed, &expected);
    expect(!drift);
    let dirty = policy::source_identity(source_observation("c", "t", true, None), source_observation("c", "t", true, None));
    let unclean = policy::original_source(&dirty, &expected);
    expect(!unclean);
    let error = source_observation("c", "t", false, Some("failed".to_string()));
    let failed = policy::original_source(&clean, &error);
    expect(!failed);
    let mut forged = policy::source_identity(source_observation("c", "t", false, None), source_observation("c", "t", false, None));
    forged.after.dirty = Some(true);
    let bad_after = policy::original_source(&forged, &expected);
    expect(!bad_after);
    forged.after.dirty = Some(false);
    forged.commit = None;
    let hidden = policy::original_source(&forged, &expected);
    expect(!hidden);
    let mut incomplete = source_observation("c", "t", false, None);
    incomplete.commit = None;
    let missing = policy::original_source(&clean, &incomplete);
    expect(good && !drift && !unclean && !failed && !bad_after && !hidden && !missing);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn immutable_producer_requires_two_full_lowercase_git_identities() {
    broadcast use vstd::array::group_array_axioms;
    let full = [49u8; 40];
    let sha256 = [49u8; 64];
    let zero = [48u8; 40];
    let short = [49u8; 39];
    let long = [49u8; 41];
    let mut upper = [49u8; 40]; upper[39] = 65;
    proof {
        assert(full@.len() == 40 && short@.len() == 39 && long@.len() == 41);
        assert forall|i: int| 0 <= i < full@.len() implies full@[i] == 49 by { }
        assert(full@[0] != 48);
        assert forall|i: int| 0 <= i < sha256@.len() implies sha256@[i] == 49 by { }
        assert(sha256@.len() == 64 && sha256@[0] != 48);
        assert forall|i: int| 0 <= i < zero@.len() implies zero@[i] == 48 by { }
        assert(upper@[39] == 65);
    }
    let good = policy::immutable_producer(&full, &full);
    let sha256_identity = policy::immutable_producer(&sha256, &sha256);
    let zero_identity = policy::immutable_producer(&zero, &full);
    let commit = policy::immutable_producer(&short, &full);
    let tree = policy::immutable_producer(&full, &long);
    let uppercase_commit = policy::immutable_producer(&upper, &full);
    let uppercase_tree = policy::immutable_producer(&full, &upper);
    expect(good && sha256_identity && !zero_identity && !commit && !tree && !uppercase_commit && !uppercase_tree);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn construction_success_requires_the_complete_ordered_execution_installation_and_owner_stage() {
    proof {
        reveal_strlit("a"); reveal_strlit("bb"); reveal_strlit("tool");
        assert("a"@.len() != "bb"@.len());
    }
    let mut expected = Vec::new(); expected.push("a".to_string()); expected.push("bb".to_string());
    let mut actual = Vec::new(); actual.push("a".to_string()); actual.push("bb".to_string());
    let mut reordered = Vec::new(); reordered.push("bb".to_string()); reordered.push("a".to_string());
    let mut installed = Vec::new(); installed.push("tool".to_string());
    let missing: Vec<String> = Vec::new();
    let mut codes = Vec::new(); codes.push(0i32); codes.push(0i32);
    let mut failed_codes = Vec::new(); failed_codes.push(0i32); failed_codes.push(17i32);
    let mut short_codes = Vec::new(); short_codes.push(0i32);
    proof {
        assert forall|i: int| 0 <= i < expected@.len() implies expected@[i]@ == actual@[i]@ by {
            assert(i == 0 || i == 1);
        }
        assert(policy::same_name_list(expected@, actual@));
        assert(expected@[0]@.len() == 1 && reordered@[0]@.len() == 2);
        assert(!policy::same_name_list(expected@, reordered@));
        assert forall|i: int| 0 <= i < codes@.len() implies codes@[i] == 0 by {
            assert(i == 0 || i == 1);
        }
        assert(failed_codes@[1] == 17 && failed_codes@.len() == 2);
        assert(codes@.len() == actual@.len() && short_codes@.len() != actual@.len());
        assert(policy::same_name_list(installed@, installed@));
        assert(installed@.len() == 1 && missing@.len() == 0);
        assert(!policy::same_name_list(installed@, missing@));
    }
    let complete = policy::construction_complete(&expected, &actual, &codes, &installed, &installed, true, false, false);
    let stage = policy::construction_complete(&expected, &actual, &codes, &installed, &installed, true, true, true);
    let unordered = policy::construction_complete(&expected, &reordered, &codes, &installed, &installed, true, false, false);
    let failed = policy::construction_complete(&expected, &actual, &failed_codes, &installed, &installed, true, false, false);
    let no_code = policy::construction_complete(&expected, &actual, &short_codes, &installed, &installed, true, false, false);
    let no_install = policy::construction_complete(&expected, &actual, &codes, &installed, &missing, true, false, false);
    let no_selection = policy::construction_complete(&expected, &actual, &codes, &installed, &installed, false, false, false);
    let no_stage = policy::construction_complete(&expected, &actual, &codes, &installed, &installed, true, true, false);
    let extra_stage = policy::construction_complete(&expected, &actual, &codes, &installed, &installed, true, false, true);
    expect(complete && stage && !unordered && !failed && !no_code && !no_install && !no_selection && !no_stage && !extra_stage);
    let passed = policy::construction_status(false, true);
    let interrupted = policy::construction_status(false, false);
    let errored = policy::construction_status(true, true);
    let missing_failed = policy::construction_status(true, false);
    expect(matches!(passed, policy::BuildStatus::Passed) && matches!(interrupted, policy::BuildStatus::Failed) && matches!(errored, policy::BuildStatus::Failed) && matches!(missing_failed, policy::BuildStatus::Failed));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn profile_sequences_keep_empty_subsets_but_reject_empty_or_duplicate_operation_names() {
    proof {
        reveal_strlit("a"); reveal_strlit("bb"); reveal_strlit("ccc"); reveal_strlit("");
        assert("a"@.len() == 1 && "bb"@.len() == 2 && "ccc"@.len() == 3);
    }
    let empty: Vec<String> = Vec::new();
    let mut names = Vec::new(); names.push("a".to_string()); names.push("bb".to_string());
    let mut duplicate = Vec::new(); duplicate.push("a".to_string()); duplicate.push("a".to_string());
    let mut blank = Vec::new(); blank.push("".to_string());
    let mut selected = Vec::new(); selected.push("bb".to_string());
    let mut missing = Vec::new(); missing.push("ccc".to_string());
    proof {
        assert forall|i: int| 0 <= i < names@.len() implies names@[i]@ != ""@ by {
            assert(i == 0 || i == 1);
            assert(names@[i]@.len() == 1 || names@[i]@.len() == 2);
        }
        assert forall|i: int, j: int| 0 <= j < i < names@.len() implies names@[i]@ != names@[j]@ by {
            assert(i == 1 && j == 0);
            assert(names@[i]@.len() != names@[j]@.len());
        }
        assert(policy::unique_names(empty@) && policy::unique_names(names@));
        assert(duplicate@[0]@ == duplicate@[1]@ && duplicate@.len() == 2);
        assert(!policy::unique_names(duplicate@));
        assert(blank@[0]@ == ""@ && blank@.len() == 1);
        assert(!policy::unique_names(blank@));
        assert(selected@.len() == 1 && selected@[0]@ == names@[1]@);
        assert(policy::name_member(names@, selected@[0]@));
        assert forall|i: int| 0 <= i < names@.len() implies names@[i]@ != missing@[0]@ by {
            assert(i == 0 || i == 1);
            assert(names@[i]@.len() != missing@[0]@.len());
        }
        assert(!policy::name_member(names@, missing@[0]@));
        assert(!policy::name_member(empty@, selected@[0]@));
    }
    let empty_names = policy::valid_names(&empty);
    let valid = policy::valid_names(&names);
    let repeated = policy::valid_names(&duplicate);
    let blank_name = policy::valid_names(&blank);
    let empty_subset = policy::names_subset(&empty, &names);
    let selected_subset = policy::names_subset(&selected, &names);
    let missing_subset = policy::names_subset(&missing, &names);
    let no_available = policy::names_subset(&selected, &empty);
    expect(empty_names && valid && !repeated && !blank_name);
    expect(empty_subset && selected_subset && !missing_subset && !no_available);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn profile_modes_require_registry_bound_current_schema_and_one_owner_phase() {
    proof {
        reveal_strlit("chrono-bootstrap/v1"); reveal_strlit("unknown");
        reveal_strlit("git-main-worktree"); reveal_strlit("other");
        reveal_strlit("cargo"); reveal_strlit("rustc"); reveal_strlit("custom");
        assert("chrono-bootstrap/v1"@.len() != "unknown"@.len());
        assert("git-main-worktree"@.len() != "other"@.len());
        assert("cargo"@.len() != "custom"@.len() && "rustc"@.len() != "custom"@.len());
    }
    let ordinary = policy::profile_options("chrono-bootstrap/v1", true, false, false, true);
    let upgrade = policy::profile_options("chrono-bootstrap/v1", true, true, false, false);
    let stage = policy::profile_options("chrono-bootstrap/v1", true, false, true, true);
    let unknown = policy::profile_options("unknown", true, false, false, true);
    let unbound = policy::profile_options("chrono-bootstrap/v1", false, false, false, true);
    let conflict = policy::profile_options("chrono-bootstrap/v1", true, true, true, true);
    let no_upgrade = policy::profile_options("chrono-bootstrap/v1", true, false, false, false);
    let main = policy::participation_mode("git-main-worktree", true);
    let relative_git = policy::participation_mode("git-main-worktree", false);
    let other = policy::participation_mode("other", true);
    let zero = policy::unique_method(0); let one = policy::unique_method(1); let two = policy::unique_method(2);
    let cargo = policy::needs_configured_tool(false, "cargo");
    let compiler = policy::needs_configured_tool(false, "rustc");
    let custom = policy::needs_configured_tool(false, "custom");
    let prerequisite = policy::needs_configured_tool(true, "cargo");
    expect(ordinary && upgrade && stage && !unknown && !unbound && !conflict && !no_upgrade);
    expect(main && !relative_git && !other && !zero && one && !two);
    expect(!cargo && !compiler && custom && prerequisite);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn bootstrap_keeps_local_owners_and_uses_coordinator_only_to_seed_linked_hosts() {
    let initial_main = policy::bootstrap_uses_local_owner(true, false);
    let installed_main = policy::bootstrap_uses_local_owner(true, true);
    let initial_linked = policy::bootstrap_uses_local_owner(false, false);
    let installed_linked = policy::bootstrap_uses_local_owner(false, true);
    expect(initial_main && installed_main && !initial_linked && installed_linked);
}

fn source_observation(commit: &str, tree: &str, dirty: bool, error: Option<String>) -> (out: policy::SourceObservation)
    ensures
        out.commit is Some, out.commit.unwrap()@ == commit@,
        out.tree is Some, out.tree.unwrap()@ == tree@,
        out.dirty == Some(dirty), out.error == error,
{
    policy::SourceObservation {
        commit: Some(commit.to_string()), tree: Some(tree.to_string()), dirty: Some(dirty), error,
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn source_identity_only_exposes_commit_and_tree_for_unchanged_clean_observations() {
    proof { reveal_strlit("c"); reveal_strlit("cc"); reveal_strlit("t"); reveal_strlit("tt"); }
    let clean = policy::source_identity(source_observation("c", "t", false, None), source_observation("c", "t", false, None));
    let dirty = policy::source_identity(source_observation("c", "t", true, None), source_observation("c", "t", true, None));
    let commit = policy::source_identity(source_observation("c", "t", false, None), source_observation("cc", "t", false, None));
    let tree = policy::source_identity(source_observation("c", "t", false, None), source_observation("c", "tt", false, None));
    let status = policy::source_identity(source_observation("c", "t", false, None), source_observation("c", "t", true, None));
    let failed_before = policy::source_identity(source_observation("c", "t", true, Some("failed".to_string())), source_observation("cc", "tt", false, None));
    let failed_after = policy::source_identity(source_observation("c", "t", false, None), source_observation("cc", "tt", true, Some("failed".to_string())));
    expect(matches!(clean.state, policy::SourceState::Clean) && clean.commit.is_some() && clean.tree.is_some());
    expect(policy::artifact_identity::equal_text(clean.commit.unwrap().as_str(), "c") && policy::artifact_identity::equal_text(clean.tree.unwrap().as_str(), "t"));
    expect(matches!(dirty.state, policy::SourceState::Dirty) && dirty.commit.is_none() && dirty.tree.is_none());
    proof {
        assert(commit.before.commit.unwrap()@.len() == 1);
        assert(commit.after.commit.unwrap()@.len() == 2);
        assert(!policy::source_observations_same(&commit.before, &commit.after));
        assert(tree.before.tree.unwrap()@.len() == 1);
        assert(tree.after.tree.unwrap()@.len() == 2);
        assert(!policy::source_observations_same(&tree.before, &tree.after));
    }
    expect(matches!(commit.state, policy::SourceState::Changed) && commit.commit.is_none() && commit.tree.is_none());
    expect(matches!(tree.state, policy::SourceState::Changed) && tree.commit.is_none() && tree.tree.is_none());
    expect(matches!(status.state, policy::SourceState::Changed) && status.commit.is_none() && status.tree.is_none());
    expect(matches!(failed_before.state, policy::SourceState::Unavailable) && failed_before.commit.is_none() && failed_before.tree.is_none());
    expect(matches!(failed_after.state, policy::SourceState::Unavailable) && failed_after.commit.is_none() && failed_after.tree.is_none());
    expect(failed_before.before.error.is_some() && failed_after.after.error.is_some());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn exit_status_keeps_original_codes_and_only_negates_positive_signals() {
    let success = policy::process_exit(Some(0), None);
    let failure = policy::process_exit(Some(17), None);
    let precedence = policy::process_exit(Some(17), Some(9));
    let signal = policy::process_exit(None, Some(9));
    let missing = policy::process_exit(None, None);
    let zero_signal = policy::process_exit(None, Some(0));
    let negative_signal = policy::process_exit(None, Some(-1));
    let minimum_code = policy::process_exit(Some(-2147483648i32), Some(9));
    let maximum_code = policy::process_exit(Some(2147483647i32), None);
    let maximum_signal = policy::process_exit(None, Some(2147483647i32));
    let minimum_signal = policy::process_exit(None, Some(-2147483648i32));
    expect(matches!(success, Some(0i32)) && matches!(failure, Some(17i32)) && matches!(precedence, Some(17i32)));
    expect(matches!(signal, Some(-9i32)) && missing.is_none());
    expect(zero_signal.is_none() && negative_signal.is_none() && minimum_signal.is_none());
    expect(minimum_code.is_some() && minimum_code.unwrap() == i32::MIN && matches!(maximum_code, Some(2147483647i32)));
    expect(matches!(maximum_signal, Some(-2147483647i32)));
}

fn executable(path: &str, hash: &str, version: &str) -> (out: Executable)
    ensures out.path@ == path@, out.sha256@ == hash@, out.version@ == version@,
{
    Executable { path: path.to_string(), sha256: hash.to_string(), version: version.to_string() }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn environment_names_reject_only_the_reserved_prefix_equals_and_nul() {
    let empty: [u8; 0] = [];
    let normal = policy::environment_key(&[65u8]);
    let missing = policy::environment_key(&empty);
    let equals = policy::environment_key(&[65u8, 61]);
    let nul = policy::environment_key(&[65u8, 0]);
    let reserved = policy::environment_key(&[67u8, 72, 82, 79, 78, 79, 95]);
    let shorter = policy::environment_key(&[67u8, 72, 82, 79, 78, 79]);
    let value_empty = policy::environment_value(&empty);
    let value_lines = policy::environment_value(&[10u8, 13, 61]);
    let value_nul = policy::environment_value(&[10u8, 0]);
    expect(normal && !missing && !equals && !nul && !reserved && shorter);
    expect(value_empty && value_lines && !value_nul);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn host_paths_require_the_declared_prefix_and_exact_normal_components() {
    let prefix = [97u8, 47];
    let good_bytes = [97u8, 47, 98];
    let hidden_bytes = [97u8, 47, 46, 98];
    let repeated_bytes = [97u8, 47, 47, 98];
    let current_bytes = [97u8, 47, 46, 47, 98];
    let parent_bytes = [97u8, 47, 46, 46];
    let trailing_bytes = [97u8, 47, 98, 47];
    let nul_bytes = [97u8, 47, 0];
    proof {
        assert forall|i: int| 0 <= i < good_bytes@.len() implies !policy::bad_path_byte(good_bytes@, i) by {
            assert(i == 0 || i == 1 || i == 2);
        }
        assert forall|i: int| 0 <= i < hidden_bytes@.len() implies !policy::bad_path_byte(hidden_bytes@, i) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
        assert(policy::bad_path_byte(repeated_bytes@, 2));
        assert(policy::bad_path_byte(current_bytes@, 2));
        assert(policy::bad_path_byte(parent_bytes@, 2));
        assert(policy::bad_path_byte(trailing_bytes@, 3));
        assert(policy::bad_path_byte(nul_bytes@, 2));
    }
    let good = policy::host_path(&good_bytes, &prefix);
    let hidden = policy::host_path(&hidden_bytes, &prefix);
    let repeated = policy::host_path(&repeated_bytes, &prefix);
    let current = policy::host_path(&current_bytes, &prefix);
    let parent = policy::host_path(&parent_bytes, &prefix);
    let trailing = policy::host_path(&trailing_bytes, &prefix);
    let nul = policy::host_path(&nul_bytes, &prefix);
    let wrong_prefix = policy::host_path(&[98u8, 47, 97], &prefix);
    expect(good && hidden && !repeated && !current && !parent && !trailing && !nul && !wrong_prefix);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn host_paths_compare_full_components_and_host_variables_are_exact() {
    proof {
        reveal_strlit("HOME"); reveal_strlit("TMPDIR"); reveal_strlit("CARGO_HOME"); reveal_strlit("RUSTUP_HOME");
        assert("RUSTUP_HOME"@.len() != "HOME"@.len());
        assert("RUSTUP_HOME"@.len() != "TMPDIR"@.len());
        assert("RUSTUP_HOME"@.len() != "CARGO_HOME"@.len());
    }
    let separate = policy::disjoint_homes(&[97u8], &[98u8]);
    let neighbor = policy::disjoint_homes(&[97u8], &[97u8, 98]);
    let same = policy::disjoint_homes(&[97u8], &[97u8]);
    let child = policy::disjoint_homes(&[97u8], &[97u8, 47, 98]);
    let parent = policy::disjoint_homes(&[97u8, 47, 98], &[97u8]);
    let home = policy::host_variable("HOME");
    let cargo = policy::host_variable("CARGO_HOME");
    let temp = policy::host_variable("TMPDIR");
    let rustup = policy::host_variable("RUSTUP_HOME");
    expect(separate && neighbor && !same && !child && !parent);
    expect(home && cargo && temp && !rustup);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn toolchain_probes_choose_only_the_required_repairs() {
    let ordinary_cargo = policy::probe_action(false, true);
    let ordinary_format = policy::probe_action(false, false);
    let ready_cargo = policy::probe_action(true, true);
    let ready_format = policy::probe_action(true, false);
    expect(matches!(ordinary_cargo, policy::ProbeAction::InstallMinimal) && matches!(ordinary_format, policy::ProbeAction::AddFormat));
    expect(matches!(ready_cargo, policy::ProbeAction::Ready) && matches!(ready_format, policy::ProbeAction::Ready));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn native_binding_requires_both_fields_and_an_explicit_platform() {
    proof {
        reveal_strlit("Darwin"); reveal_strlit("Linux");
        reveal_strlit("arm64"); reveal_strlit("x86_64");
        assert("Darwin"@.len() != "Linux"@.len());
        assert("arm64"@.len() != "x86_64"@.len());
    }
    let native = policy::NativePlatform { system: "Darwin".to_string(), machine: "arm64".to_string() };
    let system = policy::NativePlatform { system: "Linux".to_string(), machine: "arm64".to_string() };
    let machine = policy::NativePlatform { system: "Darwin".to_string(), machine: "x86_64".to_string() };
    let exact = policy::platform_matches(Some(&native), &native);
    let absent = policy::platform_matches(None, &native);
    let wrong_system = policy::platform_matches(Some(&system), &native);
    let wrong_machine = policy::platform_matches(Some(&machine), &native);
    expect(exact && !absent && !wrong_system && !wrong_machine);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn platform_registry_accepts_only_the_source_selection_schema() {
    proof {
        reveal_strlit("chrono-bootstrap-toolchains/v1");
        reveal_strlit("chrono-bootstrap-toolchains/v2");
        assert("chrono-bootstrap-toolchains/v1"@[29] != "chrono-bootstrap-toolchains/v2"@[29]);
    }
    let old = policy::registry_matches("chrono-bootstrap-toolchains/v1");
    let current = policy::registry_matches("chrono-bootstrap-toolchains/v2");
    expect(!old && current);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_rejects_direct_or_native_overrides_even_when_bindings_are_optional() {
    let normal = policy::declaration_source(true, false, false, true, false);
    let direct = policy::declaration_source(true, true, false, false, true);
    let native = policy::declaration_source(true, false, true, false, true);
    let both = policy::declaration_source(true, true, true, true, true);
    expect(matches!(normal, policy::DeclarationSource::Registry));
    expect(matches!(direct, policy::DeclarationSource::Reject) && matches!(native, policy::DeclarationSource::Reject) && matches!(both, policy::DeclarationSource::Reject));
}



#[cfg_attr(not(verus_keep_ghost), test)]
fn relocation_keeps_digest_and_version_and_only_ignores_the_old_path() {
    proof {
        reveal_strlit("old"); reveal_strlit("new"); reveal_strlit("hash");
        reveal_strlit("other"); reveal_strlit("version");
        assert("old"@[0] != "new"@[0]);
        assert("hash"@.len() != "other"@.len());
        assert("version"@.len() != "other"@.len());
    }
    let expected = executable("old", "hash", "version");
    let relocated = executable("new", "hash", "version");
    let accepted = policy::selected_matches(&relocated, &expected, true);
    let exact = policy::selected_matches(&relocated, &expected, false);
    let hash = executable("new", "other", "version");
    let version = executable("new", "hash", "other");
    let wrong_hash = policy::selected_matches(&hash, &expected, true);
    let wrong_version = policy::selected_matches(&version, &expected, true);
    expect(accepted && !exact && !wrong_hash && !wrong_version);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn inherited_compiler_and_both_wrapper_slots_are_independent_constraints() {
    proof {
        reveal_strlit("selected"); reveal_strlit("other"); reveal_strlit("");
        assert("selected"@.len() != "other"@.len());
        assert("other"@.len() != 0);
    }
    let absent = policy::compiler_selection("selected", None, None, None);
    let empty = policy::compiler_selection("selected", Some(""), Some(""), Some(""));
    let exact = policy::compiler_selection("selected", Some("selected"), None, None);
    let wrong = policy::compiler_selection("selected", Some("other"), None, None);
    let wrapper = policy::compiler_selection("selected", None, Some("other"), None);
    let workspace = policy::compiler_selection("selected", None, None, Some("other"));
    expect(absent && empty && exact && !wrong && !wrapper && !workspace);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn sha256_allows_zero_but_requires_exact_lowercase_hex_length() {
    broadcast use vstd::array::group_array_axioms;
    let zeros = [48u8; 64];
    let short = [48u8; 63];
    let long = [48u8; 65];
    let mut upper = [48u8; 64];
    let mut nul = [48u8; 64];
    upper[63] = 65;
    nul[0] = 0;
    proof {
        assert(zeros@.len() == 64);
        assert forall|i: int| 0 <= i < zeros@.len()
            implies policy::hash_byte(zeros@[i]) by {
            assert(zeros@[i] == 48);
        }
        assert(short@.len() == 63);
        assert(long@.len() == 65);
        assert(upper@[63] == 65);
        assert(nul@[0] == 0);
    }
    let accepted = policy::valid_sha256(&zeros);
    let short_hash = policy::valid_sha256(&short);
    let long_hash = policy::valid_sha256(&long);
    let upper_hash = policy::valid_sha256(&upper);
    let nul_hash = policy::valid_sha256(&nul);
    expect(accepted);
    expect(!short_hash);
    expect(!long_hash);
    expect(!upper_hash);
    expect(!nul_hash);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn template_repository_checks_observed_ascii_owner_and_name_before_writing() {
    broadcast use vstd::array::group_array_axioms;
    let mut path = [65u8, 45, 46, 95, 49];
    let host = "github.com".as_bytes();
    let ssh = "ssh.github.com".as_bytes();
    let name = [120u8];
    let dot = [46u8];
    let dotdot = [46u8,46];
    let outside = [255u8];
    proof {
        assert forall|i:int| 0 <= i < path.len() implies policy::ascii_component_byte(path@[i]) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
        assert(policy::ascii_component(path@));
        assert(policy::ascii_component(name@));
        assert(dot@ =~= seq![46u8]);
        assert(dotdot@ =~= seq![46u8,46u8]);
        assert(!policy::ascii_component_byte(outside@[0]));
    }
    expect(policy::github_repository(host,&path,&name));
    expect(policy::github_repository(ssh,&name,&path));
    expect(!policy::github_repository(host,&[],&name));
    expect(!policy::github_repository(host,&dot,&name));
    expect(!policy::github_repository(host,&name,&dotdot));
    path[3] = 47;
    assert(!policy::ascii_component_byte(path@[3]));
    expect(!policy::github_repository(host,&path,&name));
    expect(!policy::github_repository(host,&name,&outside));
    proof {
        reveal_strlit("github.com"); reveal_strlit("ssh.github.com");
    }
    expect(!policy::github_repository(&[],&name,&name));
}

}

#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::environment as admission;
#[cfg(verus_keep_ghost)]
use policy::environment as admission;

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn host_directory_admission_stops_at_the_first_unusable_entry() {
    use admission::{HostSelectionError, host_paths};
    let ok = |_value: &String| -> (result: Result<u64, u64>)
        ensures result == Ok::<u64, u64>(17),
    { Ok(17u64) };
    let bad = |_value: &String| -> (result: Result<u64, u64>)
        ensures result == Err::<u64, u64>(41),
    { Err(41u64) };
    let absent = host_paths(None, ok);
    expect(match absent { Ok(paths) => paths.len() == 0, _ => false });
    let empty: Vec<(String, String, bool)> = Vec::new();
    let present_empty = host_paths(Some(empty.as_slice()), ok);
    expect(matches!(present_empty, Err(HostSelectionError::Empty)));
    let mut rows = Vec::new();
    rows.push(("HOME".to_string(), "a".to_string(), false));
    let accepted = host_paths(Some(rows.as_slice()), ok);
    match accepted {
        Ok(paths) => {
            expect(paths.len() == 1);
            assert(admission::resolved(rows[0], paths[0], ok));
            expect(paths[0] == 17);
        },
        _ => expect(false),
    }
    rows.push(("CARGO_HOME".to_string(), "b".to_string(), true));
    let conflict = host_paths(Some(rows.as_slice()), ok);
    match conflict {
        Err(HostSelectionError::Key(_)) => {},
        Ok(_paths) => {
            assert(admission::resolved(rows[1], _paths[1], ok));
            expect(false);
        },
        Err(HostSelectionError::Path(_index, _)) => {
            proof { assert(_index@ == 0 || _index@ == 1); }
            expect(false);
        },
        _ => expect(false),
    }
    let path = host_paths(Some(rows.as_slice()), bad);
    match path {
        Err(HostSelectionError::Path(_, value)) => expect(value == 41),
        Err(HostSelectionError::Key(_index)) => {
            proof {
                assert(_index@ == 1);
                assert(admission::could_resolve(rows[0], bad));
                let p = choose|p: u64| admission::resolved(rows[0], p, bad);
            }
            expect(false);
        },
        Ok(_paths) => {
            assert(admission::resolved(rows[0], _paths[0], bad));
            expect(false);
        },
        _ => expect(false),
    }
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn prepared_environment_selects_all_paths_before_creating_any_directory() {
    use chrono_host_bootstrap::bindings::Environment;
    use chrono_host_bootstrap::environment::Prepared;
    use serde_json::{Value, json};
    use std::ffi::OsStr;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let mut inherited = Environment::new();
    inherited.insert("HOME".into(), "/inherited".into());
    inherited.insert("KEEP".into(), "retained".into());
    let config = |explicit: Value, host: Option<Value>| {
        let mut data = json!({"rust_toolchain":"fixture","environment":explicit});
        if let Some(host) = host {
            data["host_environment"] = host;
        }
        serde_json::to_vec(&data).unwrap()
    };
    let absent = Prepared::parse(root, &config(json!({}), None), &inherited).unwrap();
    assert!(absent.host_directories.is_empty());
    assert_eq!(absent.environment, inherited);
    let dirs = [
        ".chrono-harness/cache/cargo",
        ".chrono-harness/cache/home",
        ".chrono-harness/cache/tmp",
    ];
    let chosen = Prepared::parse(
        root,
        &config(
            json!({"EXPLICIT":"one"}),
            Some(json!({
                "HOME":dirs[1], "CARGO_HOME":dirs[0], "TMPDIR":dirs[2],
            })),
        ),
        &inherited,
    )
    .unwrap();
    assert_eq!(chosen.host_directories, dirs.map(|p| root.join(p)));
    for (key, relative) in ["CARGO_HOME", "HOME", "TMPDIR"].into_iter().zip(dirs) {
        assert_eq!(
            chosen.environment[OsStr::new(key)],
            root.join(relative).as_os_str()
        );
    }
    assert_eq!(chosen.environment[OsStr::new("EXPLICIT")], "one");
    assert_eq!(chosen.environment[OsStr::new("KEEP")], "retained");
    for (explicit, host, message) in [
        (
            json!({}),
            json!({}),
            "empty bootstrap host environment selection",
        ),
        (
            json!({"HOME":"explicit"}),
            json!({"CARGO_HOME":dirs[0],"HOME":dirs[1]}),
            "invalid or conflicting bootstrap host environment selection",
        ),
        (
            json!({}),
            json!({"CARGO_HOME":dirs[0],"UNSUPPORTED":dirs[1]}),
            "invalid or conflicting bootstrap host environment selection",
        ),
        (
            json!({}),
            json!({"CARGO_HOME":"outside","UNSUPPORTED":dirs[1]}),
            "invalid bootstrap path: outside",
        ),
        (
            json!({"CHRONO_RESERVED":"x"}),
            json!({}),
            "invalid bootstrap environment selection",
        ),
        (
            json!({"OK":"x\u{0}y"}),
            json!({}),
            "invalid bootstrap environment selection",
        ),
    ] {
        let error = Prepared::parse(root, &config(explicit, Some(host)), &inherited)
            .err()
            .unwrap();
        assert_eq!(error, message);
        assert!(!root.join(".chrono-harness").exists());
    }
    assert_eq!(inherited[OsStr::new("HOME")], "/inherited");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_scratch_keeps_the_child_failure_when_its_timestamp_cannot_be_refreshed() {
    use chrono_host_bootstrap::native_scratch::record_failure;
    use std::{io, path::Path};

    let mut diagnostics = Vec::new();
    let error = io::Error::other("injected timestamp error");
    assert_eq!(
        record_failure(143, Path::new("fixture"), Err(error), &mut diagnostics),
        143
    );
    let text = String::from_utf8(diagnostics).unwrap();
    assert!(text.contains("fixture") && text.contains("injected timestamp error"));
    let mut diagnostics = Vec::new();
    assert_eq!(
        record_failure(42, Path::new("fixture"), Ok(()), &mut diagnostics),
        42
    );
    assert!(diagnostics.is_empty());
}

#[cfg(verus_keep_ghost)]
use self::policy::{report_query::revision_matches, source::regular_blob};
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::{report_query::revision_matches, source::regular_blob};

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn retained_revisions_require_both_observed_identities() {
    proof {
        reveal_strlit("c"); reveal_strlit("tree");
        assert("c"@.len() != "tree"@.len());
    }
    expect(revision_matches(Some("c"), Some("tree"), "c", "tree"));
    expect(!revision_matches(None, Some("tree"), "c", "tree"));
    expect(!revision_matches(Some("c"), None, "c", "tree"));
    expect(!revision_matches(None, None, "c", "tree"));
    expect(!revision_matches(Some("tree"), Some("tree"), "c", "tree"));
    expect(!revision_matches(Some("c"), Some("c"), "c", "tree"));
}

fn check_retained_blob_cases(oid: &str)
    requires policy::artifact_identity::oid(vstd::utf8::encode_utf8(oid@)),
{
    proof {
        reveal_strlit("100644"); reveal_strlit("100755"); reveal_strlit("120000");
        reveal_strlit("blob"); reveal_strlit("tree"); reveal_strlit("path");
        reveal_strlit("other"); reveal_strlit("0");
        assert('0' as u32 == 48);
        assert(vstd::utf8::encode_scalar(48) == seq![48u8]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
        assert(vstd::utf8::encode_utf8("0"@) =~= seq![48u8]);
        assert("120000"@[1] != "100644"@[1] && "120000"@[1] != "100755"@[1]);
        assert("blob"@[0] != "tree"@[0]);
        assert("path"@.len() != "other"@.len());
    }
    expect(regular_blob(&["100644", "blob", oid], "path", "path").is_some());
    expect(regular_blob(&["100755", "blob", oid], "path", "path").is_some());
    expect(regular_blob(&["120000", "blob", oid], "path", "path").is_none());
    expect(regular_blob(&["100644", "tree", oid], "path", "path").is_none());
    expect(regular_blob(&["100644", "blob", oid], "other", "path").is_none());
    expect(regular_blob(&["100644", "blob", "0"], "path", "path").is_none());
    expect(regular_blob(&["100644", "blob"], "path", "path").is_none());
    expect(regular_blob(&["100644", "blob", oid, "extra"], "path", "path").is_none());
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_blobs_require_the_regular_mode_type_path_and_oid() {
    check_retained_blob_cases("1111111111111111111111111111111111111111");
    check_retained_blob_cases("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
}

#[cfg(verus_keep_ghost)]
use self::policy::template::{AnswerFields, starts};
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::template::AnswerFields;

verus! {
/// Exercise real physical lines. These preconditions describe the inputs of each class;
/// the expected replacement text, state transitions and endings are specified here.
fn template_answer_cases(plain: &str, repo: &str, dev: &str, replacement: &str)
    requires
        !starts(vstd::utf8::encode_utf8(plain@), vstd::utf8::encode_utf8("repository:"@)),
        !starts(vstd::utf8::encode_utf8(plain@), vstd::utf8::encode_utf8("dev_branch:"@)),
        starts(vstd::utf8::encode_utf8(repo@), vstd::utf8::encode_utf8("repository:"@)),
        !starts(vstd::utf8::encode_utf8(dev@), vstd::utf8::encode_utf8("repository:"@)),
        starts(vstd::utf8::encode_utf8(dev@), vstd::utf8::encode_utf8("dev_branch:"@)),
        ({ let bytes = vstd::utf8::encode_utf8(repo@);
            bytes.len() >= 2 && bytes[bytes.len()-2] == 13 && bytes.last() == 10 }),
        ({ let bytes = vstd::utf8::encode_utf8(dev@);
            bytes.len() > 0 && bytes.last() != 10 }),
{
    let mut fields = AnswerFields { repository: false, branch: false };
    expect(!fields.complete());
    let (text, ending) = fields.line(plain, replacement, "branch").unwrap();
    expect(policy::artifact_identity::equal_text(text, plain));
    expect(policy::artifact_identity::equal_text(ending, ""));
    let (text, ending) = fields.line(dev, replacement, "branch").unwrap();
    expect(policy::artifact_identity::equal_text(text, "branch"));
    expect(policy::artifact_identity::equal_text(ending, ""));
    expect(!fields.complete());
    expect(fields.line(dev, replacement, "branch").is_none());
    let (text, ending) = fields.line(repo, replacement, "branch").unwrap();
    expect(policy::artifact_identity::equal_text(text, replacement));
    expect(policy::artifact_identity::equal_text(ending, "\r\n"));
    expect(fields.complete());
    expect(fields.line(repo, replacement, "branch").is_none());
}
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn local_answers_and_line_endings_survive_green_template_setup() {
    template_answer_cases(
        " repository: user's own nested answer\n",
        "repository: old\r\n",
        "dev_branch: old",
        "repository: \"owner/project\"",
    );
}

#[cfg(verus_keep_ghost)]
use self::policy::{cargo_proofs::operation_directory, owner_proof::original_for};
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::{cargo_proofs::operation_directory, owner_proof::original_for};

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn compiler_proofs_require_a_named_host_directory_and_own_process() {
    let name = [65u8, 46, 95, 45, 57];
    proof {
        assert forall|i:int| 0 <= i < 5 implies policy::ascii_component_byte(name@[i]) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
        reveal_strlit("proof"); reveal_strlit("another");
        assert("proof"@.len() != "another"@.len());
    }
    expect(operation_directory(true, &name));
    expect(!operation_directory(false, &name));
    expect(!operation_directory(true, &[]));
    let dot = [46u8];
    let dotdot = [46u8,46];
    proof { assert(dot@ =~= seq![46u8]); assert(dotdot@ =~= seq![46u8,46u8]); }
    expect(!operation_directory(true, &dot));
    expect(!operation_directory(true, &dotdot));
    expect(!operation_directory(true, &[65u8,47,66]));
    expect(!operation_directory(true, &[255u8]));
    expect(original_for("proof", "proof", false));
    expect(!original_for("proof", "proof", true));
    expect(!original_for("another", "proof", false));
}
}

#[cfg(verus_keep_ghost)]
#[path = "compiler_query.rs"]
mod compiler_query;

#[cfg(verus_keep_ghost)]
#[path = "report_query.rs"]
mod report_query;

#[cfg(verus_keep_ghost)]
#[path = "support/tool.rs"]
mod compiler_fixture;

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn native_platform_preserves_the_report_consumer_machine_name() {
    proof {
        reveal_strlit("macos"); reveal_strlit("linux"); reveal_strlit("freebsd");
        reveal_strlit("aarch64"); reveal_strlit("x86_64");
        assert("linux"@[0] != "macos"@[0]);
        assert("linux"@ != "macos"@);
        assert("x86_64"@.len() != "aarch64"@.len());
        assert("freebsd"@.len() != "linux"@.len());
        assert("freebsd"@.len() != "macos"@.len());
    }
    let darwin = native_platform_names("macos", "aarch64").unwrap();
    expect(policy::artifact_identity::equal_text(darwin.0, "Darwin"));
    expect(policy::artifact_identity::equal_text(darwin.1, "arm64"));
    let mac_x86 = native_platform_names("macos", "x86_64").unwrap();
    expect(policy::artifact_identity::equal_text(mac_x86.1, "x86_64"));
    let linux = native_platform_names("linux", "aarch64").unwrap();
    expect(policy::artifact_identity::equal_text(linux.0, "Linux"));
    expect(policy::artifact_identity::equal_text(linux.1, "aarch64"));
    expect(policy::artifact_identity::equal_text(
        native_platform_names("freebsd", "x86_64").unwrap_err(), "freebsd"));
}
}

#[cfg(verus_keep_ghost)]
verus! {
fn checkout_rejects_incomplete_replies_and_preserves_owned_carriers() {
    use policy::{descriptors::needs_carrier, retention::complete_reply};
    expect(!complete_reply(&[]));
    expect(!complete_reply(&[123u8,125u8]));
    expect(complete_reply(&[123u8,125u8,10u8]));
    expect(!needs_carrier(false, 0));
    expect(needs_carrier(true, 0));
    expect(needs_carrier(false, 1));
    expect(needs_carrier(true, 3));
}

fn duplicate_message_retains_its_decoded_member_and_location(key: &str, at: &str) {
    use policy::codec::{duplicate_member, DUPLICATE_HEADER};
    let found = duplicate_member(Some(DUPLICATE_HEADER), Some(key), Some(at));
    assert(found == Some((key, at)));
    expect(duplicate_member(None, Some(key), Some(at)).is_none());
    expect(duplicate_member(Some(DUPLICATE_HEADER), None, Some(at)).is_none());
    expect(duplicate_member(Some(DUPLICATE_HEADER), Some(key), None).is_none());
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn development_check_observes_only_the_selected_git_revisions() {
    use chrono_host_bootstrap::verified_bindings::development::revisions;
    use std::ffi::OsStr;
    let status = vec!["status", "--porcelain", "--untracked-files=normal"];
    let head = vec!["rev-parse", "--verify", "HEAD^{commit}"];
    let merge_base = vec!["merge-base", "refs/remotes/origin/dev", "head"];
    let cases = [
        (
            Some("ignored"),
            vec![(status.clone(), Ok("?? new.rs"))],
            Ok(None),
        ),
        (
            Some("-base"),
            vec![
                (status.clone(), Ok("")),
                (head.clone(), Ok("head")),
                (
                    vec![
                        "rev-parse",
                        "--verify",
                        "--end-of-options",
                        "-base^{commit}",
                    ],
                    Ok("chosen"),
                ),
            ],
            Ok(Some(("chosen", "head"))),
        ),
        (
            None,
            vec![
                (status.clone(), Ok("")),
                (head.clone(), Ok("head")),
                (merge_base.clone(), Ok("ancestor")),
            ],
            Ok(Some(("ancestor", "head"))),
        ),
        (
            None,
            vec![
                (status.clone(), Ok("")),
                (head.clone(), Ok("head")),
                (merge_base, Ok("head")),
                (vec!["rev-parse", "--verify", "head^1"], Ok("parent")),
            ],
            Ok(Some(("parent", "head"))),
        ),
        (
            Some("bad"),
            vec![
                (status.clone(), Ok("")),
                (head.clone(), Ok("head")),
                (
                    vec!["rev-parse", "--verify", "--end-of-options", "bad^{commit}"],
                    Err("bad configured ref"),
                ),
            ],
            Err("bad configured ref"),
        ),
        (
            None,
            vec![
                (status.clone(), Ok("")),
                (head.clone(), Ok("head")),
                (
                    vec!["merge-base", "refs/remotes/origin/dev", "head"],
                    Err("no ancestor"),
                ),
            ],
            Err("no ancestor"),
        ),
        (
            None,
            vec![
                (status.clone(), Ok("")),
                (head.clone(), Ok("head")),
                (
                    vec!["merge-base", "refs/remotes/origin/dev", "head"],
                    Ok("head"),
                ),
                (vec!["rev-parse", "--verify", "head^1"], Err("no parent")),
            ],
            Err("no parent"),
        ),
        (
            None,
            vec![(status.clone(), Err("git status failed"))],
            Err("git status failed"),
        ),
        (
            None,
            vec![(status, Ok("")), (head, Err("missing HEAD"))],
            Err("missing HEAD"),
        ),
    ];
    for (configured, expected, result) in cases {
        let mut calls = expected.into_iter();
        let actual = revisions(
            OsStr::new("refs/remotes/origin/dev"),
            configured.map(OsStr::new),
            |args| {
                let (argv, output) = calls.next().expect("unexpected Git observation");
                assert_eq!(
                    args,
                    argv.iter().map(OsStr::new).collect::<Vec<_>>().as_slice()
                );
                output.map(str::to_owned).map_err(str::to_owned)
            },
        );
        assert!(calls.next().is_none());
        assert_eq!(
            actual
                .as_ref()
                .map(|v| v.as_ref().map(|(b, h)| (b.as_str(), h.as_str())))
                .map_err(String::as_str),
            result
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn runner_paths_reject_parent_components_before_filesystem_access() {
    use chrono_host_bootstrap::files::{checked_path, relative_path};
    use std::os::unix::fs::symlink;
    for invalid in [
        "", ".", "./x", "/", "/x", "..", "../a", "a/..", "a//../b", "a\\b", "a\0", "\n", "x\r",
    ] {
        assert!(relative_path(invalid).is_err(), "{invalid:?}");
    }
    for valid in [
        "a", "a/", "...", "..x", ".a", "a/./b", "a//b", "a/b..", "abc/..d",
    ] {
        assert_eq!(relative_path(valid), Ok(()), "{valid}");
    }
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    symlink("missing", root.join("link")).unwrap();
    assert_eq!(checked_path(root, "a//./b").unwrap(), root.join("a/b"));
    assert!(
        checked_path(root, "link/data")
            .unwrap_err()
            .contains("symlink")
    );
    assert!(
        checked_path(root, "link/..")
            .unwrap_err()
            .contains("invalid relative")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn executable_resolution_uses_the_first_file_or_an_explicit_path() {
    use chrono_host_bootstrap::files::{file_identity, identity, resolve_program, sha256};
    use std::{fs, os::unix::fs::symlink};
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    for dir in ["first", "second"] {
        fs::create_dir(root.join(dir)).unwrap();
        fs::write(root.join(dir).join("tool"), dir).unwrap();
    }
    let find = |name| resolve_program(root, name, Some("absent:first:second"));
    let first = root.join("first/tool");
    assert_eq!(find("tool").unwrap(), first);
    assert_eq!(find("second/tool").unwrap(), root.join("second/tool"));
    assert!(find("absent/tool").is_err());
    assert!(find("missing").is_err());
    assert_eq!(file_identity(&first).unwrap(), (sha256(b"first"), 5));
    let link = root.join("alias");
    symlink(&first, &link).unwrap();
    assert!(identity(&link).is_err());
    assert!(identity(&first).is_ok());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn copying_stops_on_write_failure_and_counts_each_short_write_once() {
    use chrono_host_bootstrap::files::{copy_hashed, sha256};
    let data = vec![42u8; 65537];
    let mut complete = Vec::new();
    assert_eq!(
        copy_hashed(&data[..], &mut complete).unwrap(),
        (sha256(&data), 65537)
    );
    assert_eq!(complete, data);
    let mut short = [0u8; 5];
    assert!(copy_hashed(&data[..], &mut short[..]).is_err());
    assert_eq!(short, [42; 5]);
    assert_eq!(
        copy_hashed(&[][..], std::io::sink()).unwrap(),
        (sha256(b""), 0)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_process_and_owner_report_must_agree_with_the_invocation() {
    use chrono_host_bootstrap::lifecycle::{
        owner_original, process_outcome, supported_encoding, write_destination,
    };
    assert!(!supported_encoding(None));
    assert!(supported_encoding(Some("chrono-retained-process/v1")));
    assert!(supported_encoding(Some("chrono-retained-process/v2")));
    assert!(!supported_encoding(Some("chrono-retained-process/v20")));
    let original = |count, consumer, path| {
        owner_original(
            Some("chrono-retention-consumer/v1"),
            Some(consumer),
            "bootstrap-owner:1:stage",
            Some("report"),
            count,
            path,
        )
    };
    assert!(original(1, "bootstrap-owner:1:stage", Some("report")));
    assert!(!original(2, "bootstrap-owner:1:stage", Some("report")));
    assert!(!original(1, "bootstrap-owner:1:stage", None));
    assert!(!original(1, "bootstrap-owner:2:stage", Some("report")));
    assert!(!original(1, "bootstrap-owner:1:stage", Some("other")));
    assert!(process_outcome(false, 0, || panic!("success has no failure")).is_ok());
    for (failed, code) in [(true, 0), (true, -9), (false, 7)] {
        let error = process_outcome(failed, code, || "observed".into()).unwrap_err();
        assert_eq!(error.exit_code, Some(code));
        assert_eq!(error.message, "observed");
    }
    assert_eq!(
        write_destination(Some(7), Err, || panic!("unexpected direct write")),
        Err(7)
    );
    assert_eq!(
        write_destination(None::<u8>, |_| panic!("no publication"), || Err(11)),
        Err(11)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn forwarding_keeps_the_first_failed_write() {
    use chrono_host_bootstrap::execution::write_pair;
    assert_eq!(
        write_pair(Err(3), || panic!("forward after failure")),
        Err(3)
    );
    assert_eq!(write_pair(Ok(()), || Err(4)), Err(4));
    assert_eq!(write_pair(Ok::<(), u8>(()), || Ok(())), Ok(()));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn query_writer_panic_and_failed_child_preserve_protocol_priority() {
    use chrono_host_bootstrap::execution::{output_bytes, query_result, runner_result};
    assert_eq!(query_result::<u8, _, ()>(Err(5), Err(9)), Err(9));
    assert_eq!(runner_result::<u8, _>(Err(5), Err(9)), Err(5));
    assert_eq!(runner_result(Ok(6), Err(9)), Ok((6, Err(9))));
    assert_eq!(
        query_result(Ok(6), Ok::<_, u8>(Err::<(), _>(7))),
        Ok((6, Err(7)))
    );
    assert_eq!(output_bytes(false, vec![1], vec![0xff]), Err(vec![0xff]));
    assert_eq!(output_bytes(true, vec![1], vec![0xff]), Ok(vec![1]));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn shared_originals_never_overwrite_a_conflict_or_a_read_error() {
    use chrono_host_bootstrap::shared::{Checkout, checkout, observed_original, retain_original};
    let missing = observed_original::<&[u8], _>(Err((true, 2)));
    assert_eq!(retain_original(missing, b"new", || Err(17)), Err(17));
    let denied = observed_original::<&[u8], _>(Err((false, 13)));
    assert_eq!(retain_original(denied, b"new", || panic!()), Err(13));
    for (bytes, same) in [(&b"old"[..], false), (&b"new"[..], true)] {
        assert_eq!(
            retain_original::<u8, _>(Ok(Some(bytes)), b"new", || panic!()),
            Ok(same)
        );
    }
    assert!(matches!(
        checkout::<u8, _>(false, || panic!()),
        Checkout::Linked
    ));
    for (dirty, error) in [(None, false), (Some(true), false), (Some(false), true)] {
        assert!(matches!(
            checkout(true, || (7, dirty, error)),
            Checkout::Unclean(7, _, _)
        ));
    }
    assert!(matches!(
        checkout(true, || (9, Some(false), false)),
        Checkout::Clean(9)
    ));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn owner_inputs_keep_original_precedence_and_only_guard_state_or_named_reads() {
    use chrono_host_bootstrap::profile::{
        RegisteredBytes, guarded_input, inputs, registered_bytes,
    };
    assert_eq!(
        inputs("c", "p", "s", "r", Some("u")),
        ["c", "p", "s", "r", "u"]
    );
    assert_eq!(inputs("c", "p", "s", "r", None), ["c", "p", "s", "r"]);
    assert!(matches!(
        registered_bytes("c", "c", "c", "c"),
        RegisteredBytes::Config
    ));
    assert!(matches!(
        registered_bytes("p", "c", "p", "p"),
        RegisteredBytes::Projects
    ));
    assert!(matches!(
        registered_bytes("r", "c", "p", "r"),
        RegisteredBytes::Registry
    ));
    assert!(matches!(
        registered_bytes("s", "c", "p", "r"),
        RegisteredBytes::Read
    ));
    assert!(!guarded_input(false, false));
    assert!(guarded_input(false, true));
    assert!(guarded_input(true, false));
    assert!(guarded_input(true, true));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn hosted_link_requires_a_resolved_tool_and_replaceable_destination() {
    use policy::hosted_setup::{
        Install, LinkResult, bind_link, can_bind, install_source, launch_failure, link_status,
    };
    assert!(matches!(install_source(b"mise"), Install::Staged));
    assert!(matches!(install_source(b"mise2"), Install::Download));
    for name in [b"" as &[u8], b"..", b"../tool", b"dir/tool"] {
        assert!(matches!(install_source(name), Install::Reject));
    }
    assert!(can_bind(false, || panic!("absent")));
    assert!(can_bind(true, || true));
    assert!(!can_bind(true, || false));
    let missing = bind_link(|| Err(127), || panic!("unresolved"), |_: u8| panic!());
    assert!(matches!(missing, LinkResult::Lookup(127)));
    let occupied = bind_link(|| Ok::<_, u8>(4), || false, |_| panic!("occupied"));
    assert!(matches!(occupied, LinkResult::Occupied(_)));
    let failed = bind_link(|| Ok(7), || true, |path| Err(path));
    assert!(matches!(failed, LinkResult::Attempt(_, Err(7))));
    assert_eq!(link_status(b"bin", b"bin"), 0);
    assert_eq!(link_status(b"bin", b"bins"), 1);
    assert_eq!(launch_failure(true, false), 127);
    assert_eq!(launch_failure(false, true), 126);
    assert_eq!(launch_failure(false, false), 1);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn installer_rejects_the_first_bad_tool_before_launch() {
    use policy::hosted_setup::{Install, plan_tools};
    assert!(matches!(plan_tools(&[b"mise", b"a", b".", b".."]), Err(2)));
    assert!(matches!(
        plan_tools(&[b"mise", b"tool"]).unwrap().as_slice(),
        [Install::Staged, Install::Download]
    ));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_compiler_requires_every_root_and_an_unmixed_recipe() {
    use policy::managed_check::{
        CheckPlan, collection_args, compatible, compiler_complete, covers,
    };
    assert!(!compiler_complete(false, true, 1, |_| panic!()));
    assert!(!compiler_complete(true, false, 1, |_| panic!()));
    assert!(!compiler_complete(true, true, 0, |_| panic!()));
    assert!(!compiler_complete(true, true, 2, |i| (i == 0, 1)));
    assert!(!compiler_complete(true, true, 2, |i| (true, 1 - i)));
    assert!(compiler_complete(true, true, 2, |i| (true, i + 1)));
    let split = || Some(CheckPlan::Split(true, true));
    assert!(compatible(split(), false, false, false, 0, 1, None));
    assert!(!compatible(split(), false, false, false, 1, 1, None));
    assert!(!compatible(split(), false, false, false, 0, 0, None));
    assert!(!compatible(
        split(),
        false,
        false,
        false,
        0,
        1,
        Some((true, true))
    ));
    assert!(compatible(
        Some(CheckPlan::Closure),
        false,
        false,
        false,
        0,
        1,
        Some((true, true))
    ));
    assert!(!compatible(
        Some(CheckPlan::Bootstrap(true, false)),
        false,
        false,
        false,
        0,
        1,
        None
    ));
    assert_eq!(collection_args(vec!["program".into()]), Err(4));
    assert_eq!(
        collection_args(vec!["program".into(), "input".into()]).unwrap(),
        ["input"]
    );
    assert!(covers(Some("test-execution"), Some("test:a"), "test:a"));
    assert!(!covers(Some("runtime-input"), Some("test:a"), "test:a"));
    assert!(!covers(Some("test-execution"), Some("test:b"), "test:a"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn source_observation_stops_at_failure_and_keeps_the_completed_prefix() {
    use chrono_host_bootstrap::source::observe_source;
    let initial = observe_source(
        Err("no root".into()),
        |_| panic!(),
        || panic!(),
        || panic!(),
    );
    assert!(initial.commit.is_none() && initial.tree.is_none() && initial.dirty.is_none());
    assert_eq!(initial.error.as_deref(), Some("no root"));
    let failed = observe_source(
        Ok("c".into()),
        |c| {
            assert_eq!(c, "c");
            Err("no tree".into())
        },
        || panic!(),
        || panic!(),
    );
    assert_eq!(failed.commit.as_deref(), Some("c"));
    assert!(failed.tree.is_none() && failed.dirty.is_none());
    assert_eq!(failed.error.as_deref(), Some("no tree"));
    let status = observe_source(
        Ok("c".into()),
        |_| Ok("t".into()),
        || Err("no status".into()),
        || panic!(),
    );
    assert_eq!(status.tree.as_deref(), Some("t"));
    assert!(status.dirty.is_none());
    assert_eq!(status.error.as_deref(), Some("no status"));
    for (last, expected) in [
        (Ok("c".into()), None),
        (Err("reference".into()), Some("reference")),
        (
            Ok("moved".into()),
            Some("source HEAD changed during observation"),
        ),
    ] {
        let observed = observe_source(Ok("c".into()), |_| Ok("t".into()), || Ok(true), || last);
        assert_eq!(observed.dirty, Some(true));
        assert_eq!(observed.error.as_deref(), expected);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn immutable_git_reply_is_one_exact_tree_with_one_lf() {
    use chrono_host_bootstrap::source::exact_tree;
    assert!(exact_tree(b"abc\n", b"abc"));
    for line in [
        b"abc" as &[u8],
        b"abc\r\n",
        b"abc\n\n",
        b"abd\n",
        b"",
        b"abc\0",
    ] {
        assert!(!exact_tree(line, b"abc"));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn batch_request_validates_names_and_flags_before_installing() {
    use policy::ci_batch::{declared, rust_flag, token};
    let tools = vec!["cargo-1".into(), "9".into()];
    let components = [("cargo-1".into(), "_FIXED_0".into())];
    assert!(declared(b"CHRONO_OVERRIDE", b"tmp.", &tools, &components));
    assert!(!declared(b"1", b"tmp.", &tools, &components));
    assert!(!declared(b"M", b"tmp/escape", &tools, &components));
    assert!(!declared(
        b"M",
        b"tmp",
        &tools,
        &[("other".into(), "FIXED".into())]
    ));
    assert!(!declared(
        b"M",
        b"tmp",
        &tools,
        &[("9".into(), "BAD-NAME".into())]
    ));
    for invalid in [b"" as &[u8], b"-flag", b"a_b", b"\xff"] {
        assert!(!token(invalid, false));
    }
    assert_eq!(rust_flag(0, b""), Some(false));
    assert_eq!(rust_flag(1, b"--with-rust=true"), Some(true));
    assert_eq!(rust_flag(1, b"--with-rust=false"), Some(false));
    assert_eq!(rust_flag(2, b"--with-rust"), None);
    assert_eq!(rust_flag(1, b"\xff"), None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fixed_installation_never_downgrades_a_hosted_component_failure() {
    use policy::ci_batch::{
        Admission, Component, Failure, Storage, batch_result, child_output, component, executable,
        storage,
    };
    assert!(matches!(component::<u8>(true, None), Component::Missing));
    assert!(matches!(component::<u8>(false, None), Component::Download));
    assert!(matches!(component(false, Some(7)), Component::Fixed(7)));
    assert!(matches!(
        storage(Some(1), Some(2), Some(3)),
        Storage::Direct(1)
    ));
    assert!(matches!(
        storage(None, Some(2), Some(3)),
        Storage::Direct(2)
    ));
    assert!(matches!(storage(None, None, Some(3)), Storage::Xdg(3)));
    assert!(matches!(storage::<u8>(None, None, None), Storage::Home));
    assert!(matches!(
        executable(false, || panic!("invalid path")),
        Admission::Invalid
    ));
    assert!(matches!(executable(true, || false), Admission::Denied));
    assert!(matches!(executable(true, || true), Admission::Allowed));
    assert!(matches!(
        child_output(false, 127, 3),
        Err(Failure::Child(127))
    ));
    assert!(matches!(child_output(true, 0, 3), Ok(3)));
    assert_eq!(batch_result(Err(Failure::Child(137))), Ok(137));
    assert_eq!(
        batch_result(Err(Failure::Error("disk".into()))),
        Err("disk".into())
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn owner_reuse_and_publication_stop_at_the_first_error() {
    use chrono_host_bootstrap::owner::{
        adoption_args, capabilities, qualify_original, query_reply, reuse_candidate,
    };
    let adoption = || Ok(Some((7, String::from("current"))));
    assert_eq!(
        reuse_candidate(false, || panic!(), adoption, None),
        Ok(None)
    );
    assert_eq!(
        reuse_candidate(true, || Err("inventory".into()), adoption, None),
        Err("inventory".into())
    );
    assert_eq!(
        reuse_candidate(true, || Ok(false), || panic!(), None),
        Ok(None::<i32>)
    );
    assert_eq!(
        reuse_candidate(true, || Ok(true), || Ok(None), None),
        Ok(None::<i32>)
    );
    assert_eq!(
        reuse_candidate(true, || Ok(true), || Err("query".into()), None),
        Err::<Option<i32>, _>("query".into())
    );
    for observed in [None, Some("different")] {
        assert_eq!(
            reuse_candidate(true, || Ok(true), adoption, observed).unwrap_err(),
            "owner construction must belong to the current candidate"
        );
    }
    assert_eq!(
        reuse_candidate(true, || Ok(true), adoption, Some("current")),
        Ok(Some(7))
    );
    assert_eq!(
        qualify_original(Err::<Option<i32>, _>(1), |_| panic!(), || panic!()),
        Err::<i32, _>(1)
    );
    assert_eq!(
        qualify_original(Ok(Some(7)), |id| Err(id), || panic!()),
        Err::<i32, _>(7)
    );
    assert_eq!(
        qualify_original(Ok(None::<i32>), |_| panic!(), || Ok(8)),
        Ok::<_, i32>(8)
    );
    assert!(capabilities(false, || panic!()).is_err());
    assert!(capabilities(true, || Ok(false)).is_err());
    assert_eq!(
        capabilities(true, || Err("descriptor".into())).unwrap_err(),
        "descriptor"
    );
    assert!(capabilities(true, || Ok(true)).is_ok());
    assert_eq!(
        adoption_args("/", "bin", false, Some("id")),
        ["adopted-owner-v1", "/", "bin"]
    );
    assert_eq!(
        adoption_args("/", "bin", true, None),
        ["adopted-owner-v1", "/", "bin", "--if-installed"]
    );
    assert_eq!(
        adoption_args("/", "bin", true, Some("id")),
        ["adopted-owner-v1", "/", "bin", "--if-installed", "id"]
    );
    assert_eq!(query_reply(false, || 91, || panic!()), Err::<(), _>(91));
    assert_eq!(query_reply(true, || panic!(), || Err(13)), Err::<(), _>(13));
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn stage_recovery_never_swallows_failed_observations() {
    use chrono_host_bootstrap::owner::{
        StageSource::*, inventory_root, recovery_report, stable_file, stage_source,
    };
    assert_eq!(inventory_root(b"worktree /a \xff").unwrap(), b"/a \xff");
    assert!(inventory_root(b"worktree ").is_err());
    assert!(inventory_root(b"worktree relative").is_err());
    assert!(inventory_root(b"branch /main").is_err());
    let before = (10, 4, 3);
    assert!(stable_file("1", "1", before, before, 10));
    assert!(!stable_file("1", "2", before, before, 10));
    assert!(!stable_file("1", "1", before, (10, 4, 4), 10));
    assert!(!stable_file("1", "1", before, before, 9));
    assert_eq!(
        stage_source(false, "a", || panic!(), || panic!()),
        Ok::<_, i32>(Retained)
    );
    assert_eq!(stage_source(true, "a", || Err(7), || panic!()), Err(7));
    assert_eq!(
        stage_source(true, "a", || Ok(false), || panic!()),
        Ok::<_, i32>(Recover)
    );
    assert_eq!(stage_source(true, "a", || Ok(true), || Err(8)), Err(8));
    assert_eq!(
        stage_source(true, "a", || Ok(true), || Ok("a".into())),
        Ok::<_, i32>(Slot)
    );
    assert_eq!(
        stage_source(true, "a", || Ok(true), || Ok("b".into())),
        Ok::<_, i32>(Recover)
    );
    assert!(recovery_report(true, true, Some("id"), "id"));
    assert!(!recovery_report(false, true, Some("id"), "id"));
    assert!(!recovery_report(true, false, Some("id"), "id"));
    assert!(!recovery_report(true, true, None, "id"));
    assert!(!recovery_report(true, true, Some("old"), "id"));
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn protected_install_requires_local_or_shared_identity_and_same_content() {
    use chrono_host_bootstrap::owner::{shared_install, shared_target};
    let current = Some(("bin", "old"));
    assert!(
        shared_install(
            false,
            || -> Result<(), String> { panic!() },
            || panic!(),
            |_| panic!()
        )
        .is_ok()
    );
    assert_eq!(
        shared_install(true, || Ok(1), || Ok(false), |_| panic!()).unwrap_err(),
        "lifecycle install destination differs from participation"
    );
    assert_eq!(
        shared_install(true, || Ok(1), || Ok(true), |_| Err("read".into())).unwrap_err(),
        "read"
    );
    assert!(shared_target(true, None, || panic!(), || panic!()).is_err());
    assert!(shared_target(false, None, || Ok("bin".into()), || panic!()).is_ok());
    assert_eq!(
        shared_target(false, None, || Err("missing".into()), || panic!()).unwrap_err(),
        "missing"
    );
    assert!(shared_target(false, current, || Ok("other".into()), || panic!()).is_ok());
    assert!(shared_target(false, current, || Ok("bin".into()), || Ok("new".into())).is_err());
    assert!(shared_target(true, current, || panic!(), || Ok("old".into())).is_ok());
    assert_eq!(
        shared_target(true, current, || panic!(), || Err("unreadable".into())).unwrap_err(),
        "unreadable"
    );
}
#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn sdk_installation_stops_at_the_failed_probe_or_installer() {
    use chrono_host_bootstrap::environment::{SetupError, installed, prepare_sdk};
    assert_eq!(
        prepare_sdk(Err(4), || panic!(), || panic!(), || panic!()),
        Err(4)
    );
    assert_eq!(
        prepare_sdk(Ok(false), || Err(7), || panic!(), || panic!()),
        Err(7)
    );
    assert_eq!(
        prepare_sdk(Ok(true), || panic!(), || Err(8), || panic!()),
        Err(8)
    );
    assert_eq!(
        prepare_sdk(Ok(false), || Ok(()), || Ok(false), || Err(9)),
        Err(9)
    );
    assert_eq!(
        prepare_sdk(Ok(true), || panic!(), || Ok(true), || panic!()),
        Ok::<_, u8>(())
    );
    assert!(matches!(
        installed(false, 13),
        Err(SetupError::Installer(13))
    ));
    assert!(installed(true, 0).is_ok());
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn cli_refuses_a_zero_failure_status_or_a_different_diagnostic_exit() {
    use chrono_host_bootstrap::{
        construction::{BuildFailure, cli_result, diagnostic_exit},
        environment::Failure,
    };
    use std::os::unix::process::ExitStatusExt;
    assert_eq!(cli_result(Ok(())), (0, None));
    for (code, wanted) in [
        (None, 1),
        (Some(-9), 1),
        (Some(0), 1),
        (Some(2), 2),
        (Some(255), 255),
        (Some(256), 1),
    ] {
        assert_eq!(
            cli_result(Err(BuildFailure {
                message: "error".into(),
                exit_code: code
            })),
            (wanted, Some("error".into()))
        );
    }
    let selection = BuildFailure::from(Failure::from("bad config"));
    assert_eq!(
        (selection.message, selection.exit_code),
        ("bad config".to_string(), None)
    );
    for (status, code) in [(7 << 8, 7), (9, -9)] {
        let installer = Failure::Installer(std::process::ExitStatus::from_raw(status));
        let text = installer.to_string();
        let result = BuildFailure::from(installer);
        assert_eq!((result.message, result.exit_code), (text, Some(code)));
    }
    assert_eq!(diagnostic_exit(Err(1), Some(0), |_| panic!()), Err(1));
    assert_eq!(
        diagnostic_exit(Ok(2), Some(2), |_| panic!()),
        Ok::<_, u8>(2)
    );
    assert_eq!(diagnostic_exit(Ok(0), None, |wanted| wanted), Err(0));
    assert_eq!(diagnostic_exit(Ok(5), Some(0), |wanted| wanted), Err(5));
}
#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn foreground_wait_preserves_launch_errors_and_cleanup_signal_policy() {
    use policy::component_check::{
        SignalReport::*, child_code, foreground, launch_failure, signal_label, waited,
    };
    assert_eq!(launch_failure(true, true), (127, true));
    assert_eq!(launch_failure(true, false), (127, false));
    assert_eq!(launch_failure(false, true), (126, false));
    assert_eq!(
        waited(Err::<(), _>(127), |_| panic!()),
        Err::<(u32, u8), _>(127)
    );
    assert_eq!(waited(Ok(7), |pid| Ok((pid, 42))), Ok((7, 42)));
    assert_eq!(waited(Ok(7), |_| Err(1)), Err::<(u32, u8), _>(1));
    assert_eq!(child_code(Err(126)), 126);
    assert_eq!(child_code(Ok((None, Some(15)))), 143);
    assert_eq!(
        foreground(Err::<(), _>(127), Some(true), true, false),
        Err(1)
    );
    assert_eq!(
        foreground(Err::<(), _>(127), Some(true), false, false),
        Err(127)
    );
    assert_eq!(
        foreground(Err::<(), _>(127), Some(false), true, false),
        Err(127)
    );
    assert_eq!(
        foreground(Ok(19), None, false, false),
        Ok((19, false, Quiet))
    );
    assert_eq!(
        foreground(Ok(19), Some(true), true, false),
        Ok((19, true, Pipeline))
    );
    assert_eq!(
        foreground(Ok(19), Some(false), true, true),
        Ok((19, false, Label))
    );
    assert_eq!(signal_label(9, 15, 1, 9), Some("Killed"));
    assert_eq!(signal_label(2, 15, 1, 9), None);
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn retained_responses_require_a_complete_line_and_the_selected_lease() {
    use policy::retention::{read_lease, reply, session};
    assert_eq!(session(Some(42), || panic!()), Ok::<_, u8>(42));
    assert_eq!(session(None, || Err(7)), Err::<u8, _>(7));
    assert_eq!(
        reply(b"", || "closed".into(), |_| panic!()),
        Err::<u8, _>("closed".into())
    );
    assert!(
        reply::<u8, _, _>(b"{}", || panic!(), |_| panic!())
            .unwrap_err()
            .contains("incomplete")
    );
    assert_eq!(
        reply(b"{}\n", || panic!(), |line| Ok(line.to_vec())),
        Ok(b"{}\n".to_vec())
    );
    assert_eq!(
        reply(b"bad\n", || panic!(), |_| Err("parse".into())),
        Err::<(), _>("parse".into())
    );
    assert_eq!(
        read_lease(
            Some("current"),
            |s| {
                assert_eq!(s, "current");
                Ok(Some(4))
            },
            || panic!()
        ),
        Ok::<_, u8>(Some(4))
    );
    assert_eq!(
        read_lease(Some("missing"), |_| Ok(None), || panic!()),
        Ok::<Option<u8>, u8>(None)
    );
    assert_eq!(
        read_lease(Some("slot"), |_| Err(8), || panic!()),
        Err::<Option<u8>, _>(8)
    );
    assert_eq!(
        read_lease(None, |_| panic!(), || Err(9)),
        Err::<Option<u8>, _>(9)
    );
    assert_eq!(
        read_lease(None, |_| panic!(), || Ok(())),
        Ok::<Option<u8>, u8>(None)
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn retained_descriptor_requests_end_on_short_batch_or_first_error() {
    use policy::retention::{descriptor_batch, descriptor_pages, transfer};
    use std::cell::RefCell;
    assert!(transfer(1, 1, false));
    assert!(!transfer(0, 1, false));
    assert!(!transfer(1, 2, false));
    assert!(!transfer(1, 1, true));
    assert_eq!(descriptor_batch(0, || panic!()), Ok(false));
    assert!(descriptor_batch(33, || panic!()).is_err());
    assert!(descriptor_batch(2, || Ok(1)).is_err());
    assert!(descriptor_batch(2, || Ok(3)).is_err());
    assert_eq!(
        descriptor_batch(1, || Err("recv".into())),
        Err("recv".into())
    );
    for last in [Ok(3), Err(String::from("lost"))] {
        let requests = RefCell::new(Vec::new());
        let result = descriptor_pages(|offset| {
            requests.borrow_mut().push(offset);
            match offset {
                0 | 32 => descriptor_batch(32, || Ok(32)),
                64 => descriptor_batch(3, || last.clone()),
                _ => panic!(),
            }
        });
        assert_eq!(requests.into_inner(), vec![0, 32, 64]);
        assert_eq!(result, last.map(|_| ()));
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn publication_refuses_changed_target_and_disarms_close_even_on_failed_completion() {
    use policy::retention::{acquired, complete_once, filename, reserved_write};
    assert_eq!(acquired(false, || panic!()), None::<u8>);
    assert_eq!(acquired(true, || 42), Some(42));
    assert!(filename(None, Some("report")).is_err());
    assert!(filename(Some(false), Some("report")).is_err());
    assert!(filename(Some(true), None).is_err());
    assert_eq!(filename(Some(true), Some("report")), Ok("report"));
    assert!(
        reserved_write::<(), _, _, _>(false, b"x", || panic!(), |_, _| panic!(), |_| panic!())
            .is_err()
    );
    assert_eq!(
        reserved_write(
            true,
            b"x",
            || Err::<(), _>("open".into()),
            |_, _| panic!(),
            |_| panic!()
        ),
        Err("open".into())
    );
    assert_eq!(
        reserved_write(
            true,
            b"x",
            || Ok(()),
            |_, _| Err("write".into()),
            |_| panic!()
        ),
        Err("write".into())
    );
    assert_eq!(
        reserved_write(
            true,
            b"raw",
            || Ok(Vec::new()),
            |mut file, bytes| {
                file.extend_from_slice(bytes);
                Ok(file)
            },
            |file| {
                assert_eq!(file, b"raw");
                Err("sync".into())
            }
        ),
        Err("sync".into())
    );
    for result in [Ok(()), Err("completion")] {
        let mut active = true;
        assert_eq!(complete_once(&mut active, || result), result);
        assert!(!active);
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn scratch_protection_precedes_locking_and_final_identity_must_match() {
    use chrono_host_bootstrap::native_scratch::*;
    assert!(allocation_suffix(b"1aB3456789abcdef"));
    assert!(!allocation_suffix(b"1aB3456789abcde."));
    assert!(!allocation_suffix(b"1aB3456789abcde"));
    assert_eq!(
        exclusive(true, true, || panic!(), || panic!()),
        Ok::<Option<()>, u8>(None)
    );
    assert_eq!(
        exclusive(true, false, || Ok(true), || Err(7)),
        Err::<Option<()>, _>(7)
    );
    assert_eq!(
        exclusive(true, false, || Ok(true), || Ok(None)),
        Ok::<Option<()>, u8>(None)
    );
    assert_eq!(release_checked(Ok(None), 8, || panic!()), Ok(0));
    assert_eq!(release_checked(Ok(Some(false)), 8, || panic!()), Err(8));
    assert_eq!(release_checked(Ok(Some(true)), 8, || 17), Ok(17));
    assert_eq!(
        marker_check(Ok(Some((true, 64))), || Ok(true), || panic!()),
        Ok::<_, u8>(true)
    );
    assert_eq!(
        marker_check(Ok(Some((true, 65))), || panic!(), || panic!()),
        Ok::<_, u8>(false)
    );
    assert_eq!(
        marker_check(Ok(Some((false, 0))), || panic!(), || panic!()),
        Ok::<_, u8>(false)
    );
    assert_eq!(marker_check(Err(7), || panic!(), || panic!()), Err(7));
    assert_eq!(
        signature(false, false, true, || panic!()),
        Ok::<_, u8>(false)
    );
    assert_eq!(signature(true, false, true, || Ok(true)), Ok::<_, u8>(true));
    assert_eq!(missing_marker(false, || panic!()), Ok::<_, u8>(false));
    assert_eq!(missing_marker(true, || Ok(false)), Ok::<_, u8>(false));
    assert_eq!(
        confirm_disposal(Some(10), false, || panic!(), || panic!()),
        Ok::<_, u8>(false)
    );
    assert_eq!(
        confirm_disposal(Some(10), true, || Ok(Some(21599)), || panic!()),
        Ok::<_, u8>(false)
    );
    assert_eq!(
        confirm_disposal(Some(10), true, || Ok(Some(21600)), || Ok(true)),
        Ok::<_, u8>(true)
    );
    assert_eq!(
        confirm_disposal(None, true, || panic!(), || Ok(false)),
        Ok::<_, u8>(false)
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn scratch_exit_and_maintenance_do_not_erase_an_error() {
    use chrono_host_bootstrap::native_scratch::*;
    assert_eq!(
        maintain_checked(0, 1, || panic!(), |_: (), _| panic!()),
        Err(1)
    );
    assert_eq!(
        maintain_checked(1, 1, || Ok(None), |_: (), _| panic!()),
        Ok(0)
    );
    assert_eq!(
        maintain_checked(1, 1, || Err(3), |_: (), _| panic!()),
        Err(3)
    );
    assert_eq!(
        maintain_checked(
            8,
            1,
            || Ok(Some(4)),
            |gate, seconds| Ok(gate + seconds as usize)
        ),
        Ok(12)
    );
    assert_eq!(allow_claim(true, false, || panic!(), 1, 2), Err::<(), _>(1));
    assert_eq!(allow_claim(true, true, || Ok(None), 1, 2), Err::<(), _>(2));
    assert_eq!(allow_claim(true, true, || Ok(Some(9)), 1, 2), Ok(9));
    assert_eq!(
        after_child(Some(0), None, (), |_, _| panic!(), |_| Err(9)),
        Err(9)
    );
    assert_eq!(
        after_child(
            None,
            Some(15),
            4,
            |lease, n| assert_eq!((lease, n), (4, 143)),
            |_| panic!()
        ),
        Ok::<_, u8>(143)
    );
    let observed = std::cell::Cell::new(None);
    assert_eq!(reported_exit(8, Err(12), |e| observed.set(Some(e))), 8);
    assert_eq!(observed.get(), Some(12));
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn collection_requires_all_roots_and_stops_at_first_failure() {
    use policy::{component_check::run_then_collect, hosted_setup::Operations};
    use std::cell::RefCell;
    struct Phase<'a> {
        trace: &'a RefCell<Vec<usize>>,
        base: usize,
        failure: Option<usize>,
    }
    impl Operations<usize> for Phase<'_> {
        fn apply(&mut self, i: usize) -> u8 {
            self.trace.borrow_mut().push(self.base + i);
            if Some(i) == self.failure { 19 } else { 0 }
        }
    }
    for (native, proof, collect, wanted, order) in [
        (7, None, None, 7, vec![]),
        (0, Some(1), None, 19, vec![0, 1]),
        (0, Some(2), None, 19, vec![0, 1, 2]),
        (0, None, Some(1), 19, vec![0, 1, 2, 3, 4]),
        (0, None, None, 0, vec![0, 1, 2, 3, 4, 5]),
    ] {
        let trace = RefCell::new(Vec::new());
        let mut run = Phase {
            trace: &trace,
            base: 0,
            failure: proof,
        };
        let mut gather = Phase {
            trace: &trace,
            base: 3,
            failure: collect,
        };
        assert_eq!(run_then_collect(native, 3, &mut run, &mut gather), wanted);
        assert_eq!(trace.into_inner(), order);
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn proof_modes_preserve_engine_failure_and_reject_failed_projection() {
    use policy::managed_check::{
        Diagnostic, ProofMode::*, Receipt, projected, proof_mode, proof_outcome, receipt,
    };
    assert_eq!(proof_mode(true), CandidateRun);
    assert_eq!(proof_mode(false), CacheRun);
    assert_eq!(receipt(CandidateRun, true, None::<usize>), Receipt::Missing);
    assert_eq!(receipt(CandidateRun, true, Some(7)), Receipt::Run(7));
    assert_eq!(receipt(Collect, true, Some(7)), Receipt::Project);
    assert_eq!(receipt(Collect, false, Some(7)), Receipt::Collect);
    assert_eq!(projected(0, Err("malformed")), (1, Some("malformed")));
    assert_eq!(projected(8, Err("malformed")), (1, None));
    assert_eq!(projected(8, Ok::<_, ()>(())), (8, None));
    assert_eq!(
        proof_outcome(CandidateRun, true, 42),
        (42, Diagnostic::Quiet)
    );
    assert_eq!(
        proof_outcome(CacheRun, false, 42),
        (1, Diagnostic::Verifier)
    );
    assert_eq!(proof_outcome(Collect, true, 42), (1, Diagnostic::Candidate));
    assert_eq!(proof_outcome(Collect, false, 42), (1, Diagnostic::Required));
    assert_eq!(proof_outcome(Collect, true, 0), (0, Diagnostic::Quiet));
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn originals_reject_growth_and_preserve_read_and_copy_failures() {
    use chrono_host_bootstrap::proved_build::{preserve, read_original};
    let limit = 8_388_608;
    for (file, size) in [(false, 1), (true, limit + 1)] {
        assert_eq!(
            read_original(file, size, |_| panic!(), "limit"),
            Err("limit")
        );
    }
    assert_eq!(
        read_original(
            true,
            limit,
            |n| {
                assert_eq!(n, limit + 1);
                Ok(vec![0; n as usize])
            },
            "limit"
        ),
        Err("limit")
    );
    assert_eq!(
        read_original(true, limit, |_| Err("read"), "limit"),
        Err("read")
    );
    assert_eq!(
        read_original(true, limit, |_| Ok(vec![0, 255]), "limit"),
        Ok(vec![0, 255])
    );
    assert_eq!(preserve(Err("metadata"), || panic!()), Err("metadata"));
    assert_eq!(
        preserve(Ok(false), || -> Result<(), ()> { panic!() }),
        Ok(())
    );
    assert_eq!(preserve(Ok(true), || Err("write")), Err("write"));
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn owner_requires_one_original_success_before_source_validation() {
    use chrono_host_bootstrap::proved_build::proof_original;
    let text = "original\n";
    for (file, size) in [(false, 1), (true, 0)] {
        assert_eq!(
            proof_original(
                text.into(),
                file,
                size,
                |_| panic!(),
                || panic!(),
                "library",
                "rows"
            ),
            Err("library")
        );
    }
    for rows in [vec![], vec![None], vec![Some(false)], vec![Some(true); 2]] {
        assert_eq!(
            proof_original(
                text.into(),
                true,
                1,
                |_| Ok(rows),
                || panic!(),
                "library",
                "rows"
            ),
            Err("rows")
        );
    }
    assert_eq!(
        proof_original(
            text.into(),
            true,
            1,
            |_| Err("decode"),
            || panic!(),
            "library",
            "rows"
        ),
        Err("decode")
    );
    for source in [Ok(()), Err("source")] {
        assert_eq!(
            proof_original(
                text.into(),
                true,
                1,
                |raw| {
                    assert_eq!(raw, text);
                    Ok(vec![Some(true)])
                },
                || source,
                "library",
                "rows"
            ),
            source.map(|_| text.into())
        );
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn complete_trace_cannot_substitute_a_different_library_of_the_same_name() {
    use chrono_host_bootstrap::proved_build::{Retained, retained_records};
    use chrono_host_bootstrap::verified_cargo::{
        Artifact, BuildTargets, Cargo, Record, Target, TargetIdentity,
    };
    let target = |name: &str| TargetIdentity {
        manifest: "p".into(),
        source: "s".into(),
        name: name.into(),
    };
    let targets = BuildTargets {
        library: target("n"),
        binary: target("b"),
        published: "out".into(),
    };
    let artifact = |name: &str, kind: &str| Artifact {
        package_id: "id".into(),
        manifest_path: "p".into(),
        target: Target {
            name: name.into(),
            src_path: "s".into(),
            kind: vec![kind.into()],
            crate_types: vec![kind.into()],
        },
        filenames: vec!["out".into()],
        executable: (kind == "bin").then(|| "out".into()),
        fresh: true,
    };
    let mut library = artifact("n", "lib");
    let mut records = vec![
        Record::Cargo(Cargo::Artifact(library.clone())),
        Record::Cargo(Cargo::Artifact(artifact("b", "bin"))),
        Record::Cargo(Cargo::Finished { success: true }),
    ];
    assert_eq!(
        retained_records(&records, &targets, &library),
        Retained::Valid
    );
    use chrono_host_bootstrap::proved_build::{original_stream, prior};
    use chrono_host_bootstrap::verified_cargo::Identity;
    let files = vec![Identity {
        path: "out".into(),
        sha256: "a".repeat(64),
        length: 1,
    }];
    for (failure, expected) in [
        (0, "inputs"),
        (1, "process identity"),
        (2, "hash"),
        (3, "process identity"),
        (4, "original stream"),
        (5, "stderr"),
        (6, "decode"),
        (7, ""),
    ] {
        let order = std::cell::Cell::new(0);
        let visit = |step| {
            assert_eq!(order.get() + 1, step);
            order.set(step);
        };
        let result = prior(
            "chrono-library-proof/v1",
            "key",
            "key",
            0,
            failure == 0,
            b"d",
            b"d",
            &files,
            &files,
            || {
                visit(1);
                Ok(failure != 1)
            },
            "compiler",
            || {
                visit(2);
                if failure == 2 {
                    Err("hash".to_string())
                } else {
                    Ok("compiler".into())
                }
            },
            "op",
            "op",
            failure == 3,
            || {
                visit(3);
                original_stream(
                    "stdout",
                    1,
                    "stdout",
                    if failure == 4 { 2 } else { 1 },
                    || {
                        visit(4);
                        Ok(())
                    },
                )
            },
            || {
                visit(5);
                if failure == 5 {
                    Err("stderr".into())
                } else {
                    Ok(())
                }
            },
            || {
                visit(6);
                if failure == 6 {
                    Err("decode".into())
                } else {
                    Ok(vec![
                        Record::Cargo(Cargo::Artifact(library.clone())),
                        Record::Cargo(Cargo::Artifact(artifact("b", "bin"))),
                        Record::Cargo(Cargo::Finished { success: true }),
                    ])
                }
            },
            &targets,
            &library,
        );
        assert_eq!(order.get(), [0, 1, 2, 2, 3, 5, 6, 6][failure]);
        if expected.is_empty() {
            result.unwrap();
        } else {
            assert!(result.unwrap_err().contains(expected));
        }
    }
    library.package_id = "other".into();
    assert_eq!(
        retained_records(&records, &targets, &library),
        Retained::Mismatch
    );
    records.push(Record::Proof(false));
    assert_eq!(
        retained_records(&records, &targets, &library),
        Retained::Incomplete
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn failed_verifier_never_publishes_and_preserves_diagnostic_errors() {
    use chrono_host_bootstrap::owner_proof::{finish, invocation, prepare};
    assert!(prepare::<(), _>(b"..", || panic!()).is_err());
    assert!(prepare(b"run", || Ok(((), false))).is_err());
    assert_eq!(
        finish(
            9,
            2,
            |p| {
                assert_eq!(p, 9);
                Ok(())
            },
            |_| panic!(),
            "exit"
        ),
        Err("exit")
    );
    assert_eq!(
        finish(9, -1, |_| Err("copy"), |_| panic!(), "exit"),
        Err("copy")
    );
    assert_eq!(
        finish(
            9,
            0,
            |_| panic!(),
            |p| {
                assert_eq!(p, 9);
                Err("persist")
            },
            "exit"
        ),
        Err("persist")
    );
    let argv = vec!["verus".into()];
    for (reused, pid, exit, hash, stdout, stderr, expected) in [
        (true, 1, 0, "v", true, true, false),
        (false, 0, 0, "v", true, true, false),
        (false, 1, 1, "v", true, true, false),
        (false, 1, 0, "other", true, true, false),
        (false, 1, 0, "v", false, true, false),
        (false, 1, 0, "v", true, false, false),
        (false, 1, 0, "v", true, true, true),
    ] {
        assert_eq!(
            invocation(
                "op",
                "op",
                reused,
                "verus",
                "verus",
                &argv,
                &argv,
                "/",
                Some("/"),
                pid,
                exit,
                "v",
                || {
                    assert!(!reused && pid > 0 && exit == 0);
                    Ok(hash.into())
                },
                stdout,
                stderr
            ),
            Ok(expected)
        );
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn verifier_receipt_rejects_first_changed_file_and_checks_utf8_byte_length() {
    use chrono_host_bootstrap::owner_proof::collect_original;
    for (fail, size, want) in [
        (0, 2, "identity"),
        (1, 2, "read"),
        (2, 2, "identity"),
        (3, 2, "identity"),
        (4, 2, "source"),
        (5, 1, "stdout"),
        (5, 2, ""),
    ] {
        let file = || ("digest".to_owned(), 1);
        let result = collect_original(
            fail != 0,
            file(),
            || {
                assert!(fail >= 1);
                if fail == 1 {
                    Err("read".into())
                } else {
                    Ok(file())
                }
            },
            file(),
            || {
                assert!(fail >= 2);
                Ok(if fail == 2 {
                    ("other".into(), 1)
                } else {
                    file()
                })
            },
            file(),
            || {
                assert!(fail >= 3);
                Ok(if fail == 3 {
                    ("digest".into(), 2)
                } else {
                    file()
                })
            },
            ("stdout".into(), size),
            || {
                assert!(fail >= 4);
                if fail == 4 {
                    Err("source".into())
                } else {
                    Ok("\u{e9}".into())
                }
            },
            |bytes| {
                assert_eq!(bytes, [0xc3, 0xa9]);
                "stdout".into()
            },
            "identity".into(),
            "stdout".into(),
        );
        assert_eq!(
            result,
            if want.is_empty() {
                Ok("\u{e9}".into())
            } else {
                Err(want.into())
            }
        );
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn cargo_layout_never_falls_back_or_accepts_an_unknown_target() {
    use chrono_host_bootstrap::cargo_proofs::{
        Layout, fingerprint_paths, package_selection, target_layout,
    };
    assert!(package_selection(&[], 0).is_err());
    assert!(package_selection(&["x".into(), "x".into()], 1).is_err());
    assert!(package_selection(&["a".into(), "../b".into()], 2).is_err());
    assert!(package_selection(&["a-b".into(), "b_1".into()], 2).is_ok());
    let pair = ["lib".into(), "meta".into()];
    for (kind, layout) in [("lib", Layout::Library), ("example", Layout::Example)] {
        let kinds = [kind.into()];
        assert_eq!(
            target_layout(&pair, &kinds, "n"),
            Ok((layout, &pair[0], &pair[1]))
        );
        assert!(target_layout(&pair[..1], &kinds, "n").is_err());
    }
    assert!(target_layout(&pair, &["bin".into()], "n").is_err());
    assert!(target_layout(&pair, &["lib".into(), "example".into()], "n").is_err());
    assert!(
        fingerprint_paths::<(), _, _>(true, false, false, || panic!(), || panic!(), "n").is_err()
    );
    assert!(fingerprint_paths::<(), _, _>(true, false, true, || None, || panic!(), "n").is_err());
    assert_eq!(
        fingerprint_paths(false, true, false, || panic!(), || Some(3), "n"),
        Ok(3)
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn cargo_publication_requires_identical_digest_and_size() {
    use chrono_host_bootstrap::cargo_proofs::{check_publication, nonempty, output_files};
    let unpublished = output_files(0, 1, 2, 3, false);
    assert_eq!(unpublished, [0, 1, 2]);
    assert_eq!(check_publication(&unpublished, |_| panic!(), "lib"), Ok(()));
    let published = output_files(0, 1, 2, 3, true);
    assert_eq!(published, [0, 1, 2, 3]);
    for (hash, size, ok) in [("a", 1, true), ("b", 1, false), ("a", 2, false)] {
        assert_eq!(
            check_publication(
                &published,
                |p| match p {
                    3 => Ok((hash.into(), size)),
                    0 => Ok(("a".into(), 1)),
                    _ => panic!(),
                },
                "lib"
            )
            .is_ok(),
            ok
        );
    }
    assert_eq!(
        check_publication(
            &published,
            |p| {
                assert_eq!(*p, 3);
                Err("read".into())
            },
            "lib"
        ),
        Err("read".into())
    );
    assert_eq!(
        nonempty(("a".into(), 0), || "empty".into()),
        Err("empty".into())
    );
    assert_eq!(nonempty(("a".into(), 1), || panic!()), Ok(("a".into(), 1)));
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn pinned_report_errors_never_fall_back_to_checkout() {
    use chrono_host_bootstrap::report_query::{retained_producer, retained_report};
    let revision = Some(("c", "t"));
    for (commit, tree) in [
        (None, Some("t")),
        (Some("c"), None),
        (Some("c"), Some("other")),
    ] {
        assert!(
            retained_producer::<(), _, _>(commit, tree, revision, |_, _| panic!(), || panic!())
                .is_err()
        );
    }
    assert_eq!(
        retained_producer::<(), _, _>(
            Some("c"),
            Some("t"),
            revision,
            |c, t| {
                assert_eq!((c, t), ("c", "t"));
                Err("git".into())
            },
            || panic!()
        ),
        Err("git".into())
    );
    assert_eq!(
        retained_producer(None, None, None, |_, _| panic!(), || Ok(2)),
        Ok(2)
    );
    assert!(retained_report::<(), _>(false, || panic!()).is_err());
    assert_eq!(
        retained_report::<(), _>(true, || Err("stream".into())),
        Err("stream".into())
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn dependency_bytes_require_full_source_coverage_before_checksum_query() {
    use chrono_host_bootstrap::proved_build::{
        checked_dependency, mark_source, owner_sources, source_path,
    };
    assert_eq!(source_path(true, || 1, || panic!()), Ok(1));
    assert_eq!(source_path(false, || panic!(), || Ok(2)), Ok(2));
    assert_eq!(
        source_path::<(), _, _>(
            false,
            || panic!(),
            || Err("missing compiler working directory".into())
        ),
        Err("missing compiler working directory".into())
    );
    let mut seen = vec![false; 3];
    mark_source(&mut seen, |i| i != 1);
    assert_eq!(seen, [true, false, true]);
    assert!(checked_dependency(vec![42], &seen, |_| panic!()).is_err());
    assert!(checked_dependency(vec![42], &vec![], |_| panic!()).is_err());
    mark_source(&mut seen, |i| i == 1);
    assert_eq!(seen, [true; 3]);
    assert_eq!(
        checked_dependency(vec![42], &seen, |_| Err("query".into())),
        Err("query".into())
    );
    assert!(checked_dependency(vec![42], &seen, |_| Ok(false)).is_err());
    assert_eq!(
        checked_dependency(vec![42], &seen, |bytes| Ok(bytes == &[42])),
        Ok(vec![42])
    );
    for original in [Ok(vec![42]), Err("read".to_owned())] {
        let want = if original.is_ok() { "unknown" } else { "read" };
        assert_eq!(
            owner_sources(
                "other",
                1,
                || original,
                |_| panic!(),
                |_| panic!(),
                "unknown".into(),
                "changed".into()
            ),
            Err(want.into())
        );
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn setup_rolls_back_only_the_successful_prefix_and_keeps_restore_errors() {
    use chrono_host_bootstrap::template::{change_bytes, transaction};
    use std::cell::RefCell;
    let visits = RefCell::new(Vec::new());
    let error = transaction(
        5,
        |i| {
            visits.borrow_mut().push((i, false));
            if i == 3 {
                Err("primary".into())
            } else {
                Ok(())
            }
        },
        |i| {
            visits.borrow_mut().push((i, true));
            if i == 1 {
                Ok(())
            } else {
                Err(format!(" restore {i}"))
            }
        },
    )
    .unwrap_err();
    assert_eq!(error, "primary restore 2 restore 0");
    assert_eq!(
        visits.into_inner(),
        [
            (0, false),
            (1, false),
            (2, false),
            (3, false),
            (2, true),
            (1, true),
            (0, true)
        ]
    );
    assert_eq!(
        transaction(1, |_| Err("first".into()), |_| panic!()),
        Err("first".into())
    );
    assert_eq!(transaction(2, |_| Ok(()), |_| panic!()), Ok(()));
    assert_eq!(
        change_bytes::<(), _, _>(Some(b"x"), Some(b"x"), |_| panic!(), || panic!()),
        Ok(())
    );
    assert_eq!(
        change_bytes::<(), _, _>(None, None, |_| panic!(), || panic!()),
        Ok(())
    );
    assert_eq!(
        change_bytes(Some(b"x"), None, |_| panic!(), || Err("remove")),
        Err("remove")
    );
    assert_eq!(
        change_bytes(
            Some(b"x"),
            Some(b""),
            |new| {
                assert!(new.is_empty());
                Err("write")
            },
            || panic!()
        ),
        Err("write")
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn template_rendering_preserves_unrelated_lines_and_rejects_late_duplicates() {
    use chrono_host_bootstrap::template::answers;
    let mut lines = vec!["repository: old\r\n", "other: true\n", "dev_branch: old"];
    assert_eq!(
        answers(&lines, "r", "b").as_deref(),
        Some("r\r\nother: true\nb")
    );
    lines.push("repository: duplicate\n");
    lines.push("tail");
    assert!(answers(&lines, "r", "b").is_none());
    assert!(answers(&lines[..2], "r", "b").is_none());
    assert!(answers(&[], "r", "b").is_none());
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn template_setup_keeps_source_and_event_errors_and_commits_answers_last() {
    use chrono_host_bootstrap::template::*;
    assert!(origin_target(false, true, || panic!(), || panic!(), "invalid").is_err());
    assert_eq!(
        origin_target(true, true, || panic!(), || panic!(), "invalid"),
        Ok(None)
    );
    assert_eq!(
        origin_target(true, false, || Err("event"), || panic!(), "invalid"),
        Err("event")
    );
    assert_eq!(
        origin_target(
            true,
            false,
            || Ok(event_default(true, Some("main"))),
            || panic!(),
            "invalid"
        ),
        Ok(Some("main".into()))
    );
    assert_eq!(
        origin_target(
            true,
            false,
            || Ok(event_default(false, Some("main"))),
            || Err("remote"),
            "invalid"
        ),
        Err("remote")
    );
    assert_eq!(source_branch(None, || Err("conflict")), Err("conflict"));
    assert_eq!(optional_file(Err((true, "missing"))), Ok(None));
    assert_eq!(optional_file(Err((false, "denied"))), Err("denied"));
    assert_eq!(
        setup_changes::<_, (), _, _>(true, true, || panic!(), || panic!(), 3, 4),
        Ok(vec![3])
    );
    assert_eq!(
        setup_changes(false, true, || Err("workflow"), || panic!(), 3, 4),
        Err("workflow")
    );
    assert_eq!(
        setup_changes(false, true, || Ok(vec![1, 2]), || Err("sync"), 3, 4),
        Err("sync")
    );
    assert_eq!(
        setup_changes::<_, (), _, _>(false, false, || Ok(vec![1, 2]), || panic!(), 3, 4),
        Ok(vec![1, 2, 3, 4])
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn workflow_selection_preserves_independent_targets_and_rejects_invalid_registries() {
    use chrono_host_bootstrap::template::*;
    assert_eq!(selector("other", 0), ConfigKind::Direct);
    assert_eq!(selector("chrono-git-configs/v2", 0), ConfigKind::Missing);
    assert_eq!(
        selector("chrono-git-configs/v2", 1),
        ConfigKind::Unsupported
    );
    assert_eq!(selector("chrono-git-configs/v1", 2), ConfigKind::Platforms);
    assert!(registry_path(false, None, None).is_err());
    assert!(registry_path(true, Some(false), None).is_err());
    assert!(registry_path(true, Some(true), Some(None)).is_err());
    assert_eq!(
        registry_path(true, Some(true), Some(Some("path"))),
        Ok(Some("path"))
    );
    assert!(!migrate(true, "main", "dev"));
    assert!(!migrate(false, "dev", "dev"));
    assert!(migrate(false, "main", "dev"));
    assert_eq!(
        workflow_edit::<_, (), _>("release", "dev", || Ok(9)),
        Ok(None)
    );
    assert_eq!(
        workflow_edit::<_, (), _>("dev", "dev", || Ok(9)),
        Ok(Some(9))
    );
    assert!(!separate_output(false, true));
    assert!(!separate_output(true, false));
    assert_eq!(
        merge_target(Some("a".into()), "b".into(), false, "blank", |a, b| {
            assert_eq!((a.as_str(), b.as_str()), ("a", "b"));
            "conflict"
        }),
        Err("conflict")
    );
    assert_eq!(include_check(true, false, false, || "empty"), Err("empty"));
    assert_eq!(include_check(false, true, true, || "empty"), Ok(false));
    assert_eq!(include_check(false, true, false, || "empty"), Ok(true));
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn entry_lookup_and_pipeline_preserve_platform_and_worker_failures() {
    use chrono_host_bootstrap::template::*;
    assert_eq!(lookup_failure(false, true, false, false, true), None);
    assert_eq!(lookup_failure(true, false, false, true, true), None);
    assert_eq!(
        lookup_failure(true, true, false, true, true),
        Some((false, "command not found", 127))
    );
    assert_eq!(
        lookup_failure(true, false, true, true, true),
        Some((true, "Permission denied", 1))
    );
    assert_eq!(
        lookup_failure(true, false, true, false, true),
        Some((false, "Permission denied", 127))
    );
    assert_eq!(parameter(false, None), ("parameter not set", 2));
    assert_eq!(parameter(true, Some("required")), ("required", 1));
    assert!(!executable_probe(false, || panic!()));
    assert_eq!(pipeline::<u8, u8, _>(Err("sed"), Err("awk")), Err("awk"));
    assert_eq!(pipeline::<_, _, ()>(Ok(17), Ok(9)), Ok(17));
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn package_installer_runs_only_after_a_required_successful_update() {
    use chrono_host_bootstrap::template::{on_success, package_update};
    assert_eq!(
        package_update::<(), _, _>(b"Darwin", b"v", || panic!(), || panic!()),
        Ok(0)
    );
    assert_eq!(
        package_update::<(), _, _>(b"Linux", b"v", || Ok(vec![118]), || panic!()),
        Ok(0)
    );
    assert_eq!(
        package_update(b"Linux", b"v", || Err("query"), || panic!()),
        Err("query")
    );
    for code in [Ok(7), Err("launch")] {
        assert_eq!(
            package_update(
                b"Linux",
                b"v",
                || Ok(vec![]),
                || on_success(code, || panic!())
            ),
            code
        );
    }
    assert_eq!(
        package_update(
            b"Linux",
            b"v",
            || Ok(vec![119]),
            || on_success(Ok(0), || Err("install"))
        ),
        Err("install")
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn stage_plan_rejects_bad_tool_names_and_unsupported_recipe_paths() {
    use chrono_host_bootstrap::template::*;
    let names = ["a".into(), "2-".into()];
    assert!(validate_plan(b"_.-", Some(true), Some(&names)).is_ok());
    for prefix in [b"".as_slice(), b"a/b", b"a b"] {
        assert!(validate_plan(prefix, Some(true), None).is_err());
    }
    assert!(validate_plan(b"x", Some(false), None).is_err());
    assert!(validate_plan(b"x", None, Some(&names)).is_err());
    assert!(validate_plan(b"x", Some(true), Some(&[])).is_err());
    assert!(validate_plan(b"x", Some(true), Some(&["first".into(), "bad_name".into()])).is_err());
    assert!(!valid_declaration(b"-name", b"CHECK"));
    assert!(!valid_declaration(b"name", b"CHECK_1"));
    assert!(valid_declaration(b"name-1", b"CHECK_ME"));
    assert!(valid_declaration(b"name", b""));
    assert_eq!(origin_parts(Some(None), Some(("host", "name"))), None);
    assert_eq!(
        origin_parts(None, Some(("host", "name"))),
        Some(("host", "name"))
    );
    assert!(!same_directory(1, 2, 1, 3));
    assert!(diagnostic_line(false, "abc").is_err());
    assert!(check_stage(true, true, false).is_err());
    assert!(check_stage(false, true, true).is_err());
    assert!(check_stage(true, false, true).is_err());
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn installation_stops_before_executing_any_unverified_manager() {
    use chrono_host_bootstrap::template::*;
    assert_eq!(choose_manager(false, false, false), Manager::Reject);
    assert_eq!(choose_manager(true, true, false), Manager::Existing);
    assert_eq!(choose_manager(true, true, true), Manager::Stage);
    assert_eq!(choose_manager(false, true, false), Manager::Stage);
    assert_eq!(
        stage_after_refresh::<(), _>(Ok(15), || panic!(), true),
        Ok(Err(15))
    );
    assert_eq!(
        stage_after_refresh(Ok(0), || Err("packages"), true),
        Err("packages")
    );
    assert_eq!(
        stage_after_refresh::<(), _>(Ok(0), || Ok(0), true),
        Ok(Ok(true))
    );
    assert_eq!(
        bind_manager::<(), _, _, _>(Ok(2), || panic!(), || panic!(), || panic!()),
        Ok(2)
    );
    assert_eq!(
        bind_manager::<(), _, _, _>(Ok(0), || Ok(8), || panic!(), || panic!()),
        Ok(8)
    );
    assert_eq!(
        bind_manager(Ok(0), || Ok(0), || Err("chmod"), || panic!()),
        Err("chmod")
    );
    assert_eq!(
        bind_manager::<(), _, _, _>(Ok(0), || Ok(0), || Ok(0), || Ok(9)),
        Ok(9)
    );
    assert_eq!(
        cleanup_result(Err("error"), false, 44, true, |_| panic!(), |_| panic!()),
        Err("error")
    );
    assert_eq!(
        cleanup_result(
            Err("error"),
            true,
            44,
            true,
            |e| assert_eq!(e, "error"),
            |line| {
                assert_eq!(line, 44);
                Ok(0)
            }
        ),
        Ok(1)
    );
    assert_eq!(
        cleanup_result::<(), _, _>(
            Ok(8),
            true,
            44,
            false,
            |_| panic!(),
            |line| {
                assert_eq!(line, 1);
                Ok(13)
            }
        ),
        Ok(13)
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn zero_trap_exit_still_stops_linking_and_fallback_requires_successful_install() {
    use chrono_host_bootstrap::template::*;
    for code in [0, 1, 19] {
        assert_eq!(
            link_sequence::<(), _>(3, |i| match i {
                0 => Ok(None),
                1 => Ok(Some(code)),
                _ => panic!(),
            }),
            Ok(Some(code))
        );
    }
    assert_eq!(
        link_sequence(2, |i| {
            assert_eq!(i, 0);
            Err("link")
        }),
        Err("link")
    );
    assert_eq!(link_sequence::<(), _>(2, |_| Ok(None)), Ok(None));
    assert_eq!(
        resolve_tool::<(), _, _>(true, vec![1], || panic!(), || panic!()),
        Ok(Ok(vec![1]))
    );
    assert_eq!(
        resolve_tool::<(), _, _>(false, vec![], || Ok(8), || panic!()),
        Ok(Err(8))
    );
    assert_eq!(
        resolve_tool::<(), _, _>(false, vec![1], || Ok(0), || Ok((false, 7, vec![2]))),
        Ok(Err(7))
    );
    assert_eq!(
        resolve_tool::<(), _, _>(false, vec![1], || Ok(0), || Ok((true, 0, vec![2]))),
        Ok(Ok(vec![2]))
    );
    assert_eq!(
        fixed_tool(b"wrong", b"dir/", b"/bin", || panic!()),
        FixedTool::Invalid
    );
    assert_eq!(
        fixed_tool(b"dir/1/bin", b"dir/", b"/bin", || false),
        FixedTool::NotExecutable
    );
    assert_eq!(
        fixed_tool(b"dir/1/bin", b"dir/", b"/bin", || true),
        FixedTool::Use
    );
}
