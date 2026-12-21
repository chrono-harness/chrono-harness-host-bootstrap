#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{expect, policy};
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::verified_bindings as policy;
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
#[path = "support/expect.rs"]
mod expectation;
#[cfg(not(verus_keep_ghost))]
use expectation::expect;

#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::bindings::{Declarations, Environment, NativePlatform};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::fs;

#[cfg(not(verus_keep_ghost))]
fn native() -> NativePlatform {
    NativePlatform {
        system: "fixture-system".into(),
        machine: "fixture-machine".into(),
    }
}

#[cfg(not(verus_keep_ghost))]
fn bytes(value: &Value) -> Vec<u8> {
    serde_json::to_vec(value).unwrap()
}

#[cfg(not(verus_keep_ghost))]
fn direct() -> Value {
    let binding = json!("rustup");
    json!({"require_tool_bindings":true,
        "native_platform":{"system":"fixture-system", "machine":"fixture-machine"},
        "tool_bindings":{"cargo":binding, "rustc":binding}})
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn current_json_boundary_preserves_required_bindings_and_rejects_ambiguity() {
    assert!(
        Declarations::parse(b"{}", &native(), None)
            .unwrap()
            .is_none()
    );
    assert!(
        Declarations::parse(&bytes(&direct()), &native(), None)
            .unwrap()
            .is_some()
    );
    for config in [
        json!({"require_tool_bindings":true}),
        json!({"require_tool_bindings":1}),
        json!({"tool_bindings":null}),
        json!({"tool_bindings_registry":"registry", "tool_bindings":{}}),
        json!({"tool_bindings_registry":"registry", "native_platform":{}}),
    ] {
        assert!(
            Declarations::parse(&bytes(&config), &native(), None).is_err(),
            "accepted {config}"
        );
    }
    let mut wrong = direct();
    wrong["native_platform"]["machine"] = json!("another-machine");
    assert!(Declarations::parse(&bytes(&wrong), &native(), None).is_err());
    for key in ["sha256", "version", "path", "allow_relocation", "length"] {
        let mut config = direct();
        config["tool_bindings"]["cargo"] = json!({(key):"0".repeat(64)});
        assert!(Declarations::parse(&bytes(&config), &native(), None).is_err());
    }
    assert!(
        Declarations::parse(
            b"{\"require_tool_bindings\":false,\"require_tool_bindings\":true}",
            &native(),
            None
        )
        .is_err()
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registry_reads_only_the_explicit_platform_and_keeps_exact_tool_keys() {
    let config = bytes(&json!({"rust_toolchain":"1.95.0", "tool_bindings_registry":"registered"}));
    let original = json!({"schema":"chrono-bootstrap-toolchains/v2",
        "platforms":{"fixture-system/fixture-machine":{"tools":{"cargo":"rustup","rustc":"rustup"}}}});
    assert!(
        Declarations::parse(&config, &native(), Some(&bytes(&original)))
            .unwrap()
            .is_some()
    );
    for (pointer, value) in [
        ("/schema", json!("chrono-bootstrap-toolchains/v1")),
        (
            "/platforms/fixture-system~1fixture-machine/tools",
            json!({"cargo":"rustup"}),
        ),
        (
            "/platforms/fixture-system~1fixture-machine/tools",
            json!({"cargo":"rustup","rustc":"rustup","extra":"rustup"}),
        ),
        (
            "/platforms/fixture-system~1fixture-machine/tools/rustc",
            json!({"version":"1.95.0"}),
        ),
    ] {
        let mut registry = original.clone();
        *registry.pointer_mut(pointer).unwrap() = value;
        assert!(Declarations::parse(&config, &native(), Some(&bytes(&registry))).is_err());
    }
    let mut invalid = original;
    invalid["platforms"]["other"] =
        json!({"tools":{"cargo":"rustup","rustc":"rustup"},"sha256":"0".repeat(64)});
    assert!(Declarations::parse(&config, &native(), Some(&bytes(&invalid))).is_err());
    assert!(Declarations::parse(&config, &native(), None).is_err());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn rustup_selection_accepts_compatible_builds_and_checks_execution_and_redirects() {
    let directory = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(directory.path()).unwrap();
    let fixture = env!("CARGO_BIN_EXE_chrono-test-bootstrap-tool");
    for name in ["rustup", "cargo", "rustc"] {
        fs::copy(fixture, root.join(name)).unwrap();
    }
    let rustup = root.join("rustup");
    let cargo = root.join("cargo");
    let rustc = root.join("rustc");
    let mut environment = Environment::new();
    environment.insert("RUSTUP_TOOLCHAIN".into(), "1.95.0".into());
    environment.insert("RUSTC".into(), rustc.as_os_str().to_owned());
    let declarations = Declarations::parse(&bytes(&direct()), &native(), None)
        .unwrap()
        .unwrap();
    let select = |env: &Environment| declarations.select(&root, &rustup, "1.95.0", env);
    let result = select(&environment).unwrap();
    assert_eq!(result.cargo.path, cargo.to_str().unwrap());
    assert_eq!(
        result.rustc.sha256,
        hex::encode(Sha256::digest(fs::read(&rustc).unwrap()))
    );
    environment.insert("TEST_VERSION".into(), "1.96.0 (vendor)".into());
    let next = select(&environment).unwrap();
    assert_eq!(next.rustc.version, "rustc 1.96.0 (vendor)");
    assert_eq!(next.cargo.version, "cargo 1.96.0 (vendor)");

    for key in ["RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"] {
        let mut wrapped = environment.clone();
        wrapped.insert(key.into(), "must-not-run".into());
        assert!(select(&wrapped).unwrap_err().contains("wrapper"));
    }
    let mut wrong = environment.clone();
    wrong.insert("RUSTC".into(), cargo.into_os_string());
    assert!(select(&wrong).unwrap_err().contains("compiler"));
    let mut failed = environment.clone();
    failed.insert("TEST_FAIL".into(), "1".into());
    let error = select(&failed).unwrap_err();
    assert!(
        error.contains("17") && error.contains("probe unavailable"),
        "{error}"
    );
    let replacement = root.join("replacement");
    fs::write(&replacement, b"replacement").unwrap();
    environment.insert("TEST_REPLACE".into(), replacement.into_os_string());
    assert!(
        select(&environment)
            .unwrap_err()
            .contains("changed during version probe")
    );
}

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn required_direct_bindings_need_a_matching_platform_and_declaration() {
    let accepted = policy::declaration_source(false, true, true, true, true);
    let wrong = policy::declaration_source(false, true, true, true, false);
    let missing = policy::declaration_source(false, false, true, true, true);
    let missing_platform = policy::declaration_source(false, true, false, true, true);
    let optional = policy::declaration_source(false, true, false, false, false);
    let unbound = policy::declaration_source(false, false, false, false, false);
    expect(matches!(accepted, policy::DeclarationSource::Direct) && matches!(optional, policy::DeclarationSource::Direct));
    expect(matches!(wrong, policy::DeclarationSource::Reject) && matches!(missing, policy::DeclarationSource::Reject) && matches!(missing_platform, policy::DeclarationSource::Reject));
    expect(matches!(unbound, policy::DeclarationSource::Unbound));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn a_full_chunk_may_end_exactly_at_the_limit() {
    expect(matches!(policy::add_stream_bytes(u64::MAX - 8, 8), Some(v) if v == u64::MAX));
    expect(policy::add_stream_bytes(u64::MAX - 8, 9).is_none());
    expect(matches!(policy::add_stream_bytes(0, 0), Some(0)));
}

}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn probe_admission_rejects_path_redirects_and_preserves_command_failure() {
    use chrono_host_bootstrap::bindings::{
        absolute_tool, admit_compiler, declarations, probe_result, registry_tools,
    };
    use policy::DeclarationSource;
    assert_eq!(
        declarations::<u8, _, _>(DeclarationSource::Unbound, || panic!(), || panic!()),
        Ok(None)
    );
    assert!(declarations::<u8, _, _>(DeclarationSource::Reject, || panic!(), || panic!()).is_err());
    assert_eq!(
        declarations(DeclarationSource::Direct, || Ok(3), || panic!()),
        Ok(Some(3))
    );
    assert_eq!(
        declarations::<u8, _, _>(
            DeclarationSource::Registry,
            || panic!(),
            || Err("registry".into())
        ),
        Err("registry".into())
    );
    assert_eq!(
        registry_tools::<u8, _, _>("v1", || panic!(), || "invalid".into()),
        Err("invalid".into())
    );
    assert!(absolute_tool::<(), _>(false, "cargo", || panic!()).is_err());
    assert!(admit_compiler(1, 2, "/a", Some("/b"), None, None).is_err());
    assert!(admit_compiler(1, 2, "/a", None, None, Some("wrapper")).is_err());
    assert_eq!(
        admit_compiler(1, 2, "/a", Some("/a"), Some(""), None),
        Ok((1, 2))
    );
    assert_eq!(
        probe_result("a".into(), "b", Err("command".into()), "tool", None).unwrap_err(),
        "command"
    );
    assert_eq!(
        probe_result("a".into(), "b", Ok("v".into()), "tool", None).unwrap_err(),
        "tool changed during version probe"
    );
    let e = probe_result("a".into(), "a", Ok("v".into()), "tool", Some("/tool")).unwrap();
    assert_eq!(
        (e.path.as_str(), e.sha256.as_str(), e.version.as_str()),
        ("/tool", "a", "v")
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn a_receipt_requires_both_workers_and_a_terminal_exit_or_signal() {
    use chrono_host_bootstrap::execution::terminal;
    let status = Ok((None, Some(9)));
    assert_eq!(terminal(status.clone(), Ok(1), Ok(2)), Ok((-9, 1, 2)));
    assert_eq!(
        terminal(Ok((Some(7), Some(9))), Ok(1), Ok(2)),
        Ok((7, 1, 2))
    );
    assert!(terminal(Ok((None, Some(0))), Ok(1), Ok(2)).is_err());
    assert_eq!(
        terminal::<u8>(Err("wait".into()), Err("out".into()), Err("err".into())),
        Err("wait".into())
    );
    assert_eq!(
        terminal::<u8>(status.clone(), Err("out".into()), Err("err".into())),
        Err("out".into())
    );
    assert_eq!(
        terminal(status, Ok(1), Err("err".into())),
        Err("err".into())
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn development_command_and_diagnostics_keep_context() {
    use policy::development::*;
    invoke_check(
        (),
        Some((7, "base".into(), "head".into())),
        |_, _| panic!(),
        |_, flag, path, base, head| {
            assert_eq!(
                (flag, path, base.as_str(), head.as_str()),
                ("--scoped", 7, "base", "head")
            );
        },
    );
    let native = invoke_check(
        String::new(),
        None::<(u8, String, String)>,
        |_, flag| flag.into(),
        |_, _, _, _, _| panic!(),
    );
    assert_eq!(native, "--native");
    assert!(!runnable(false, || panic!()));
    assert!(!runnable(true, || false));
    assert!(runnable(true, || true));
    assert_eq!(escape_kind(39, 39, false), Escape::Slash);
    assert_eq!(escape_kind(32, 39, true), Escape::Literal);
    assert_eq!(escape_kind(10, 39, true), Escape::Newline);
    assert_eq!(escape_kind(65536, 39, true), Escape::Hex(8));
    assert_eq!(
        decoding_span(2, None, 0xe2),
        (2, false, "unexpected end of data")
    );
    assert_eq!(
        decoding_span(3, Some(1), 0xff),
        (1, true, "invalid start byte")
    );
    assert_eq!(
        launch_message(
            "raw".into(),
            None,
            Some("git"),
            |_, _| panic!(),
            |_| panic!()
        ),
        "raw"
    );
    assert_eq!(
        launch_message(
            "raw".into(),
            Some(2),
            Some("git"),
            |_, _| "missing".into(),
            |p| format!("'{p}'")
        ),
        "missing: 'git'"
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn executable_and_transfer_do_not_recover_failed_reads_or_writes() {
    use chrono_host_bootstrap::files::*;
    assert_eq!(
        lookup(b"bin/tool", || Err::<(), _>("missing"), || panic!()),
        Err("missing")
    );
    assert_eq!(lookup(b"tool", || panic!(), || Ok::<_, ()>(42)), Ok(42));
    assert!(relative_path("path/../tool").is_err());
    assert!(relative_path("path/file..txt").is_ok());
    assert_eq!(
        transfer_chunk(Err("read"), 3, |_| panic!(), |_, _| panic!()),
        Err("read")
    );
    assert_eq!(
        transfer_chunk(Ok::<_, ()>(0), 3, |_| panic!(), |_, _| panic!()),
        Ok((3, 0))
    );
    assert_eq!(
        transfer_chunk(Ok(5), 3, |_| Err("write"), |_, _| panic!()),
        Err("write")
    );
    let written = std::cell::Cell::new(0);
    assert_eq!(
        transfer_chunk(
            Ok(5),
            3,
            |n| {
                written.set(n);
                Ok::<_, ()>(())
            },
            |hash, n| {
                assert_eq!(written.get(), n);
                hash + n
            }
        ),
        Ok((8, 5))
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn input_guards_short_circuit_and_report_paths_require_a_declaration() {
    use chrono_host_bootstrap::profile::*;
    assert_eq!(
        input_lease::<u8, u8, (), _, _>(false, false, || panic!(), |_| panic!()),
        Ok(None)
    );
    assert_eq!(
        input_lease::<u8, u8, _, _, _>(true, false, || Err("scope"), |_| panic!()),
        Err("scope")
    );
    assert_eq!(
        input_lease::<_, u8, _, _, _>(false, true, || Ok(1), |_| Err("lease")),
        Err("lease")
    );
    assert_eq!(
        input_lease(true, true, || Ok(12), |s| Ok::<_, ()>(s + 1)),
        Ok(Some((13, 12)))
    );
    assert_eq!(
        declared_path::<(), _, _>(b"ci/../x", b"ci/", || panic!(), || "unsafe".into()),
        Err("unsafe".into())
    );
    assert_eq!(
        declared_path::<(), _, _>(b"ci/x", b"ci/", || Err("io".into()), || panic!()),
        Err("io".into())
    );
    assert!(report_file::<(), _>(None, |_| panic!()).is_err());
    assert_eq!(report_file(Some("path"), |s| Ok(s)), Ok("path"));
    assert_eq!(
        inputs("cfg", "projects", "script", "registry", Some("upgrade")),
        ["cfg", "projects", "script", "registry", "upgrade"]
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn operation_streams_preserve_transport_failures_and_output_identity() {
    use chrono_host_bootstrap::execution::*;
    assert_eq!(
        operation_pipes::<u8, u8>(None, None),
        Err("missing operation stdout")
    );
    assert_eq!(
        operation_pipes::<_, u8>(Some(7), None),
        Err("missing operation stderr")
    );
    assert_eq!(operation_pipes(Some(7), Some(9)), Ok((7, 9)));
    assert_eq!(
        worker_result::<u8, _>(Err(()), "panic"),
        Err("panic".into())
    );
    assert_eq!(
        worker_result::<u8, ()>(Ok(Err("copy".into())), "panic"),
        Err("copy".into())
    );
    assert_eq!(
        stream_receipt(Err("copy".into()), || panic!()).unwrap_err(),
        "copy"
    );
    assert!(stream_receipt(Ok(("digest".into(), 5)), || Ok(None)).is_err());
    let stream = stream_receipt(Ok(("digest".into(), 5)), || Ok(Some("file"))).unwrap();
    assert_eq!(
        (stream.path.as_str(), stream.sha256.as_str(), stream.size),
        ("file", "digest", 5)
    );
    let args = ["{operation-output}".into(), "arg".into()];
    assert!(checked_arguments("tool".into(), &args, None, |_| panic!()).is_err());
    assert!(
        checked_arguments(
            "tool".into(),
            &args,
            Some("../bad"),
            chrono_host_bootstrap::files::relative_path
        )
        .is_err()
    );
    assert_eq!(
        checked_arguments(
            "tool".into(),
            &args,
            Some("ok"),
            chrono_host_bootstrap::files::relative_path
        )
        .unwrap(),
        ["tool", "ok", "arg"]
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn query_failure_precedence_keeps_the_original_diagnostic() {
    use chrono_host_bootstrap::compiler::runner_diagnostic_length;
    use policy::query_bytes;
    assert_eq!(runner_diagnostic_length(b"x\n\n"), 1);
    assert_eq!(runner_diagnostic_length(b"\n\n"), 0);
    assert_eq!(runner_diagnostic_length(b"x\r\n"), 2);
    assert_eq!(
        query_bytes(
            false,
            vec![1],
            vec![9],
            Err(3),
            || panic!(),
            |d| format!("{d:?}"),
            |_| panic!()
        ),
        Err("[9]".into())
    );
    assert_eq!(
        query_bytes(
            false,
            vec![1],
            vec![],
            Err(3),
            || "status".into(),
            |_| panic!(),
            |_| panic!()
        ),
        Err("status".into())
    );
    assert_eq!(
        query_bytes(
            true,
            vec![1],
            vec![9],
            Err(3),
            || panic!(),
            |_| panic!(),
            |e| e.to_string()
        ),
        Err("3".into())
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn local_dispatch_skips_runner_and_failed_git_never_decodes_stdout() {
    use policy::development::*;
    assert_eq!(dispatch::<u8, _, _>(Err("git"), || panic!()), Err("git"));
    assert_eq!(dispatch::<u8, (), _>(Ok(None), || panic!()), Ok(None));
    assert_eq!(
        dispatch::<u8, _, _>(Ok(Some(("a".into(), "b".into()))), || Err("missing")),
        Err("missing")
    );
    assert_eq!(
        dispatch::<_, (), _>(Ok(Some(("a".into(), "b".into()))), || Ok(8)),
        Ok(Some((8, "a".into(), "b".into())))
    );
    assert_eq!(
        find_runner::<u8, _, _>(true, true, || panic!(), || panic!()),
        None
    );
    assert_eq!(
        find_runner::<u8, _, _>(false, true, || None, || panic!()),
        None
    );
    assert_eq!(find_runner(false, false, || panic!(), || Some(7)), Some(7));
    assert_eq!(
        git_result::<u8, _, _, _>(false, || panic!(), || "status"),
        Err("status")
    );
    assert_eq!(
        git_result::<u8, _, _, _>(true, || Err("decode"), || panic!()),
        Err("decode")
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn git_diagnostics_distinguish_status_signals_and_encoding_failures() {
    use policy::development::*;
    assert_eq!(
        termination(Some(1), Some(9), Some("KILL")),
        Termination::Code(1)
    );
    assert_eq!(
        termination(None, Some(9), Some("KILL")),
        Termination::Signal(9, "KILL")
    );
    assert_eq!(termination(None, None, None), Termination::Unknown(0));
    assert_eq!(encoding_failure(true, 0xc2), "unexpected end of data");
    assert_eq!(encoding_failure(false, 0xf4), "invalid continuation byte");
    assert_eq!(encoding_failure(false, 0xf5), "invalid start byte");
    assert_eq!(diagnostic_quote(true, false), 34);
    assert_eq!(diagnostic_quote(true, true), 39);
    for (code, width) in [(255, 2), (256, 4), (65535, 4), (65536, 8)] {
        assert_eq!(escape_width(code), width);
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn profile_rejects_missing_ambiguous_or_unconfigured_operations_before_launch() {
    use chrono_host_bootstrap::profile::*;
    assert!(
        method_for::<u8>("build", None)
            .unwrap_err()
            .contains("unknown")
    );
    assert!(
        method_for::<u8>("build", Some(vec![]))
            .unwrap_err()
            .contains("ambiguous")
    );
    assert!(method_for("build", Some(vec![1, 2])).is_err());
    assert_eq!(method_for("build", Some(vec![7])), Ok(7));
    assert!(tool_available("build", false, "cargo", || panic!()).is_ok());
    assert!(tool_available("build", true, "cargo", || false).is_err());
    assert!(tool_available("build", false, "other", || false).is_err());
    assert_eq!(
        report_required::<(), _>(false, false, false, || panic!()),
        Ok(())
    );
    assert_eq!(
        report_required(false, true, false, || Err("report")),
        Err("report")
    );
    let ops = vec!["install".to_string()];
    let repeats = vec!["install".to_string(); 2];
    assert!(configuration("chrono-bootstrap/v1", true, true, false, &ops, &ops, &ops).is_ok());
    assert!(
        configuration(
            "chrono-bootstrap/v1",
            true,
            true,
            false,
            &repeats,
            &ops,
            &ops
        )
        .is_err()
    );
    assert!(
        configuration(
            "chrono-bootstrap/v1",
            true,
            true,
            false,
            &ops,
            &ops,
            &vec![]
        )
        .is_err()
    );
    assert!(unique_installations(&repeats).is_err());
    assert!(participation("git-main-worktree", false).is_err());
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn bootstrap_environment_rejects_bad_keys_before_install_and_preserves_selected_versions() {
    use chrono_host_bootstrap::environment::*;
    assert!(assignment(b"CHRONO_X", b"1").is_err());
    assert!(assignment(b"TMP", b"a\0b").is_err());
    assert!(assignment(b"TMP", b"").is_ok());
    assert_eq!(incremental_value(None), None);
    assert_eq!(incremental_value(Some(false)), Some("0"));
    assert_eq!(incremental_value(Some(true)), Some("1"));
    assert_eq!(
        version_text::<(), _>(Some("bound"), || panic!()),
        Ok("bound".into())
    );
    assert_eq!(version_text(None, || Err("probe")), Err("probe"));
    assert_eq!(compiler_environment(None), None);
    assert_eq!(
        compiler_environment(Some("compiler")),
        Some([
            ("RUSTC", "compiler"),
            ("RUSTC_WRAPPER", ""),
            ("RUSTC_WORKSPACE_WRAPPER", "")
        ])
    );
    for (declarations, expected) in [
        (Err("bindings".to_string()), "bindings"),
        (Ok(()), "config"),
    ] {
        let result = activate_after_parse::<_, (), (), (), _, _>(
            declarations,
            || {
                assert_eq!(expected, "config");
                Err("config".into())
            },
            |_, _| panic!(),
        );
        assert!(matches!(result,Err(SetupError::Selection(e)) if e==expected));
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn failed_or_mismatched_download_never_publishes() {
    use chrono_host_bootstrap::download::{obtain, publish_archive};
    assert_eq!(
        obtain::<u8, _, _, _>(Err("metadata"), || panic!(), || panic!()),
        Err("metadata")
    );
    assert_eq!(
        obtain::<_, (), _, _>(Ok(true), || Ok(1), || panic!()),
        Ok(1)
    );
    assert_eq!(
        obtain::<u8, _, _, _>(Ok(false), || panic!(), || Err("network")),
        Err("network")
    );
    let digest = "a".repeat(64);
    assert_eq!(
        publish_archive(
            false,
            "status",
            digest.as_bytes(),
            || panic!(),
            || panic!(),
            "wrong"
        ),
        Err("status")
    );
    assert_eq!(
        publish_archive(
            true,
            "status",
            digest.as_bytes(),
            || Ok("b".repeat(64)),
            || panic!(),
            "wrong"
        ),
        Err("wrong")
    );
    assert_eq!(
        publish_archive(
            true,
            "status",
            digest.as_bytes(),
            || Ok(digest.clone()),
            || Err("persist"),
            "wrong"
        ),
        Err("persist")
    );
    assert_eq!(
        publish_archive(
            true,
            "status",
            digest.as_bytes(),
            || Ok(digest.clone()),
            || Ok(()),
            "wrong"
        ),
        Ok(digest)
    );
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn hosted_packages_stop_at_the_failed_operation() {
    use policy::hosted_setup::*;
    assert_eq!(
        linux_packages("macos-arm64", || panic!(), || panic!(), || panic!()),
        Ok(())
    );
    assert_eq!(
        linux_packages("linux-x64", || Err(42), || panic!(), || panic!()),
        Err(42)
    );
    assert_eq!(
        linux_packages(
            "linux-x64",
            || Ok(true),
            || after_success(Err(17), || panic!()),
            || panic!()
        ),
        Err(17)
    );
    assert_eq!(
        linux_packages(
            "linux-x64",
            || Ok(false),
            || panic!(),
            || upgrade_package(b"1", b"1", || panic!())
        ),
        Ok(())
    );
    assert_eq!(
        upgrade_package(b"1", b"2", || after_success(Err(19), || panic!())),
        Err(19)
    );
    assert_eq!(
        upgrade_package(b"1", b"", || after_success(Ok(()), || Err(23))),
        Err(23)
    );
    assert_eq!(platform_config("linux-x64", true), None);
    assert_eq!(platform_config("linux-x64", false), Some("linux-x86_64"));
    assert_eq!(platform_config("macos-arm64", false), Some("macos-aarch64"));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn hosted_selection_and_check_keep_lookup_errors_and_order() {
    use policy::hosted_setup::*;
    assert_eq!(shell_bytes(b"\0a\0\xff\n\0"), b"a\xff\n");
    assert_eq!(
        select_programs(true, || panic!(), || panic!(), || panic!(), 1),
        Err(None)
    );
    assert_eq!(
        select_programs(false, || 12, || panic!(), || panic!(), 1),
        Err(Some(12))
    );
    assert_eq!(
        select_programs(false, || 0, || Err(13), || panic!(), 1),
        Err(Some(13))
    );
    assert_eq!(
        select_programs(false, || 0, || Ok(vec![2]), || false, 1),
        Ok(vec![2])
    );
    assert_eq!(
        select_programs(false, || 0, || Ok(vec![2]), || true, 1),
        Ok(vec![2, 1])
    );
    assert_eq!(check_steps(0), [0]);
    assert_eq!(check_steps(2), [0, 1, 2]);
    assert_eq!(
        check_step(0, || link_status(b"old", b"new"), |_| panic!()),
        1
    );
    assert_eq!(
        check_step(2, || panic!(), |position| [11, 22][position]),
        22
    );
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn broken_installation_request_never_reaches_the_first_check() {
    assert_eq!(
        policy::hosted_setup::check_request(Err(15), |_: ()| panic!()),
        15
    );
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn storage_rejection_precedes_flags_and_stops_at_the_first_conflict() {
    use policy::ci_batch::{RequestState::*, admit_request, storage_conflict};
    assert_eq!(
        storage_conflict(|i| match i {
            0 => Ok(("data", false)),
            1 => Ok(("install", true)),
            _ => Err("late"),
        }),
        Ok(Some("install"))
    );
    assert_eq!(
        storage_conflict(|i| match i {
            0 | 1 => Ok((i, false)),
            2 => Err("cycle"),
            _ => panic!(),
        }),
        Err("cycle")
    );
    assert_eq!(
        storage_conflict::<_, (), _>(|i| Ok((i, i == 3))),
        Ok(Some(3))
    );
    assert_eq!(storage_conflict::<_, (), _>(|i| Ok((i, false))), Ok(None));
    assert!(matches!(
        admit_request::<(), (), (), _>(false, || panic!(), 1, b"?"),
        Ok(Invalid)
    ));
    assert!(matches!(
        admit_request::<_, _, (), _>(true, || Ok((1, Some("data"))), 1, b"?"),
        Ok(Storage("data", _))
    ));
    assert!(matches!(
        admit_request::<_, (), (), _>(true, || Ok((1, None)), 1, b"?"),
        Ok(Flags(_))
    ));
    assert!(matches!(
        admit_request::<_, (), (), _>(true, || Ok((1, None)), 1, b"--with-rust"),
        Ok(Ready(1, true))
    ));
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn retained_session_checks_framing_before_using_descriptors() {
    use policy::retention::*;
    assert!(!live_session(0));
    assert!(live_session(1));
    assert_eq!(send_request(Err("json"), || panic!()), Err("json"));
    assert_eq!(send_request(Ok(()), || Err("newline")), Err("newline"));
    for (n, marker, truncated) in [(1, 1, true), (0, 1, false), (1, 0, false)] {
        assert!(receive_rights(n, marker, truncated, || panic!()).is_err());
    }
    assert_eq!(receive_rights(1, 1, false, || Ok(3)), Ok(3));
    assert_eq!(
        receive_rights(1, 1, false, || Err("io".into())),
        Err("io".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn retained_handles_close_once_even_after_a_lost_reply() {
    use policy::retention::*;
    assert_eq!(retained_handle(None::<u8>, |_| panic!()), None::<u8>);
    assert_eq!(retained_handle(Some(7), |token| token + 1), Some(8));
    let mut active = true;
    assert_eq!(close_publication(&mut active, || Err("lost")), Err("lost"));
    assert!(!active);
    assert_eq!(close_publication::<(), _>(&mut active, || panic!()), Ok(()));
    active = true;
    assert_eq!(complete_once(&mut active, || Err("io")), Err("io"));
    assert_eq!(close_publication::<(), _>(&mut active, || panic!()), Ok(()));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn profile_preserves_registration_sources_and_operation_roles() {
    use chrono_host_bootstrap::profile::*;
    let first = vec!["prepare".into()];
    let rest = vec!["build".into(), "install".into()];
    for (index, name, prerequisite) in [
        (0, "prepare", true),
        (1, "build", false),
        (2, "install", false),
    ] {
        let (actual, early) = registration_step(&first, &rest, index);
        assert_eq!((actual.as_str(), early), (name, prerequisite));
    }
    let (config, projects, registry) = (vec![1], vec![2], vec![3]);
    for (name, value) in [
        ("cfg", "1"),
        ("projects", "2"),
        ("registry", "3"),
        ("script", "4"),
    ] {
        assert_eq!(
            registration_digest(
                name,
                ("cfg", &config),
                ("projects", &projects),
                ("registry", &registry),
                || {
                    assert_eq!(name, "script");
                    Ok(vec![4])
                },
                |data| data[0].to_string()
            ),
            Ok(value.into())
        );
    }
    assert_eq!(
        registration_digest(
            "other",
            ("cfg", &config),
            ("projects", &projects),
            ("registry", &registry),
            || Err("read".into()),
            |_| panic!()
        ),
        Err("read".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn profile_checks_sources_before_installation_destinations() {
    use chrono_host_bootstrap::profile::*;
    assert_eq!(owner_paths(Some(1), Some(2), Err, |_| panic!()), Err(1));
    assert_eq!(owner_paths(None::<u8>, Some(2), |_| panic!(), Err), Err(2));
    assert_eq!(
        installation_paths("bad", "bin", |name, prefix| {
            assert_eq!((name, prefix), ("bad", ""));
            Err("source")
        }),
        Err("source")
    );
    assert_eq!(
        installation_paths("src", "bin", |name, prefix| {
            match (name, prefix) {
                ("src", "") => Ok(()),
                ("bin", ".chrono-harness/bin/") => Err("target"),
                _ => panic!(),
            }
        }),
        Err("target")
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn declared_compiler_and_platform_must_match_real_observations() {
    use chrono_host_bootstrap::bindings::*;
    assert!(!bindings_required(None));
    assert!(bindings_required(Some(true)));
    assert!(registry_input::<u8>(None).is_err());
    assert_eq!(
        platform_tools(None::<u8>, || "missing".into()),
        Err("missing".into())
    );
    assert_eq!(platform_tools(Some(7), || panic!()), Ok(7));
    assert_eq!(
        inherited_compiler::<_, u8, (), _>(Some(("empty", true)), |_| panic!()),
        Ok(None)
    );
    assert_eq!(
        inherited_compiler::<_, u8, _, _>(Some(("bad", false)), Err),
        Err("bad")
    );
    assert_eq!(
        regular_executable(Err("stat".into()), || panic!()),
        Err("stat".into())
    );
    assert_eq!(
        regular_executable(Ok(false), || "link".into()),
        Err("link".into())
    );
    assert_eq!(regular_executable(Ok(true), || panic!()), Ok(()));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn sdk_assignments_keep_order_and_probe_errors() {
    use chrono_host_bootstrap::environment::*;
    assert!(assign_explicit(b"BAD=KEY", b"value", || panic!()).is_err());
    let values = sdk_environment(Vec::new(), "stable", Some(false), |mut log, key, value| {
        log.push((key, value));
        log
    });
    assert_eq!(
        values,
        [
            ("RUSTUP_TOOLCHAIN", "stable"),
            ("CARGO_TERM_COLOR", "never"),
            ("CARGO_INCREMENTAL", "0")
        ]
    );
    assert_eq!(sdk_environment(0, "stable", None, |n, _, _| n + 1), 2);
    assert_eq!(
        sdk_versions::<u8, u8, _, _, _>(|| Err("cargo"), || panic!()),
        Err("cargo")
    );
    assert_eq!(
        sdk_versions::<_, u8, _, _, _>(|| Ok(1), || Err("rustc")),
        Err("rustc")
    );
    assert_eq!(
        sdk_versions::<_, _, (), _, _>(|| Ok(1), || Ok(2)),
        Ok((1, 2))
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn hosted_failures_retain_shell_context_and_status() {
    use policy::hosted_setup::*;
    assert_eq!(
        diagnostic_site(Site::Check(3), true),
        (".chrono-harness/check-installation.sh", "line ", 3)
    );
    assert_eq!(
        diagnostic_site(Site::Bootstrap(6), false),
        (".chrono-harness/ci/bootstrap.sh", "", 6)
    );
    assert_eq!(shell_reason(true), (1, "unbound variable", ""));
    assert_eq!(
        shell_reason(false),
        (2, "parameter not set", "cannot create ")
    );
    assert_eq!(
        launch_reason(true, false, true),
        (127, Some("command not found"))
    );
    assert_eq!(
        launch_reason(false, true, false),
        (126, Some("Permission denied"))
    );
    assert_eq!(launch_reason(false, false, true), (1, None));
    assert_eq!(
        capture_result(Err::<(), _>(7), "", |_| panic!(), |e| e),
        ("", 7)
    );
    assert_eq!(
        capture_result(Ok::<_, ()>(("out", 8)), "", |v| v, |_| panic!()),
        ("out", 8)
    );
    assert_eq!(required_path(Some(("", true)), true, || 2), Err(2));
    assert_eq!(required_path(Some(("", true)), false, || panic!()), Ok(""));
    assert_eq!(required_path::<u8, _>(None, false, || 1), Err(1));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn staged_manager_and_occupied_links_do_not_trigger_download_or_replacement() {
    use policy::hosted_setup::*;
    assert_eq!(
        install_argument(7, "mise", &Install::Staged, |_, _| panic!()),
        7
    );
    assert_eq!(install_argument(7, 2, &Install::Download, |n, m| n + m), 9);
    assert_eq!(locate_tool(b"mise", || 1, || panic!()), Ok(1));
    assert_eq!(
        locate_tool(b"other", || panic!(), || Err::<u8, _>(21)),
        Err(21)
    );
    assert_eq!(
        link_result(bind_link(|| Ok(1), || false, |_| panic!()), || 1),
        Err(1)
    );
    assert_eq!(
        link_result(bind_link(|| Ok(1), || true, |_| Err(12)), || panic!()),
        Err(12)
    );
    assert_eq!(selection_error(Some(71), || panic!()), 71);
    assert_eq!(selection_error(None, || 1), 1);
    assert_eq!(check_output(1, false, |_| panic!()), 1);
    assert_eq!(check_output(1, true, |n| n + 1), 2);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn hosted_checksum_dispatch_retains_failure_and_delegation_skips_platform_lookup() {
    use policy::hosted_setup::*;
    assert_eq!(
        platform_setting::<u8, _>("linux-x64", true, |_| panic!()),
        Ok(None)
    );
    assert_eq!(
        platform_setting("linux-x64", false, |key| Ok(key)),
        Ok(Some("linux-x86_64"))
    );
    assert_eq!(
        platform_setting::<u8, _>("macos-arm64", false, |_| Err(8)),
        Err(8)
    );
    let unexpected = |_: u8| -> Result<(), u8> { panic!() };
    assert_eq!(
        perform_step(
            19,
            Setup::Checksum,
            unexpected,
            unexpected,
            unexpected,
            unexpected,
            unexpected,
            Err,
            unexpected,
            unexpected,
            unexpected,
            unexpected,
            unexpected,
            unexpected,
            unexpected,
            unexpected
        ),
        Err(19)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn managed_registration_rejects_empty_and_incomplete_coverage() {
    use policy::managed_check::*;
    assert_eq!(project_edges(true, None::<u8>, |_| panic!()), Ok(()));
    assert_eq!(
        project_edges(false, None::<u8>, |_| panic!()),
        Err("invalid project_edges")
    );
    assert_eq!(
        record_seed(Err("manifest"), |_| panic!()),
        Err("manifest".into())
    );
    assert_eq!(record_seed(Ok(None), |_| panic!()), Ok(()));
    assert_eq!(
        record_seed(Ok(Some(b"file")), |id| {
            assert_eq!(id, b"file");
            Err("decode".into())
        }),
        Err("decode".into())
    );
    assert_eq!(
        collect_coverage(Some("test-execution"), Some("other"), "target", || panic!()),
        Ok(())
    );
    assert_eq!(
        collect_coverage(Some("test-execution"), Some("target"), "target", || Err(
            "missing seeds".into()
        )),
        Err("missing seeds".into())
    );
    assert_eq!(require_coverage(Coverage::Complete, || panic!()), Ok(()));
    assert_eq!(
        require_coverage(Coverage::Empty, || panic!()),
        Err("Cargo reported no local manifests".into())
    );
    assert_eq!(
        require_coverage(Coverage::Missing, || "path".into()),
        Err("path".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn managed_report_preserves_separator_escape_and_write_errors() {
    use policy::managed_check::*;
    assert_eq!(report_separator::<(), _>(true, || panic!()), Ok(()));
    assert_eq!(
        report_separator(false, || Err("separator")),
        Err("separator")
    );
    assert_eq!(
        report_unit((), 126, |_, b| Err(b), |_, _| panic!()),
        Err(126)
    );
    assert_eq!(
        report_unit((), 127, |_, _| panic!(), |_, u| Err(u)),
        Err(127)
    );
    assert_eq!(
        report_unit((), 0xd800, |_, _| panic!(), |_, u| Err(u)),
        Err(0xd800)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn batch_storage_defaults_and_rejections_precede_the_manager() {
    use policy::ci_batch::*;
    assert_eq!(
        storage_path(Storage::Direct("custom"), || panic!()),
        Ok(("custom", ""))
    );
    assert_eq!(
        storage_path(Storage::Xdg("xdg"), || panic!()),
        Ok(("xdg", "/mise"))
    );
    assert_eq!(
        storage_path(Storage::Home, || Some("home")),
        Ok(("home", "/.local/share/mise"))
    );
    assert_eq!(
        storage_path::<u8, _>(Storage::Home, || None),
        Err("HOME: parameter not set")
    );
    assert_eq!(storage_roots(0, None, None, None, 1, 2), [0, 1, 1, 2]);
    assert_eq!(storage_roots(0, Some(3), None, Some(4), 1, 2), [0, 3, 3, 4]);
    assert_eq!(storage_roots(0, None, Some(5), None, 1, 2), [0, 1, 5, 2]);
    for (declared, conflict, flag, expected) in [
        (
            false,
            None,
            "",
            Err("invalid batch installer declaration".to_string()),
        ),
        (true, Some(7), "bad", Ok(2)),
        (
            true,
            None,
            "bad",
            Err("expected --with-rust or --with-rust=true|false".to_string()),
        ),
    ] {
        let state = admit_request(
            declared,
            || {
                assert!(declared);
                Ok::<_, ()>(("ctx", conflict))
            },
            1,
            flag.as_bytes(),
        )
        .unwrap();
        let mut warning = None;
        assert_eq!(
            dispatch_request(state, |p| warning = Some(p), |_, _| panic!()),
            expected
        );
        assert_eq!(warning, conflict);
    }
    let state =
        admit_request(true, || Ok::<_, ()>(("ctx", None::<u8>)), 1, b"--with-rust").unwrap();
    assert_eq!(
        dispatch_request(
            state,
            |_| panic!(),
            |c, r| {
                assert_eq!((c, r), ("ctx", true));
                Err("manager".into())
            }
        ),
        Err("manager".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn batch_missing_or_denied_tools_cannot_fall_back_to_download() {
    use policy::ci_batch::*;
    assert!(
        matches!(select_component(component(true,None::<u8>),||"missing".into(),|_|panic!()),Err(Failure::Error(s)) if s=="missing")
    );
    let mut fixed = None;
    assert!(select_component(component(true, Some(42)), || panic!(), |p| fixed = Some(p)).is_ok());
    assert!(
        matches!(prepare_tool(fixed, |p| {assert_eq!(p,42);Ok(executable(false,||panic!()))}, ||"invalid".into(), ||panic!()),Err(Failure::Error(s)) if s=="invalid")
    );
    assert!(matches!(
        prepare_tool(
            fixed,
            |_| Ok(executable(true, || false)),
            || panic!(),
            || panic!()
        ),
        Err(Failure::Child(1))
    ));
    assert!(matches!(
        prepare_tool(fixed, |_| Err(Failure::Child(9)), || panic!(), || panic!()),
        Err(Failure::Child(9))
    ));
    let mut downloaded = false;
    assert!(prepare_tool(None::<u8>, |_| panic!(), || panic!(), || downloaded = true).is_ok());
    assert!(downloaded);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn batch_stage_write_and_link_failures_keep_the_original_result() {
    use policy::ci_batch::*;
    assert_eq!(
        install_directory::<_, u8, _, _>(false, 0, Some(1), || panic!(), |_| panic!()),
        Ok(0)
    );
    assert_eq!(
        install_directory(true, 0, None, || Err(8), |_| panic!()),
        Err(8)
    );
    assert_eq!(
        install_directory(true, 0, Some(1), || panic!(), |p| Err(p + 1)),
        Err(2)
    );
    assert_eq!(
        install_directory(true, 0, None, || Ok(3), |p| Err(p + 1)),
        Err(4)
    );
    assert_eq!(trust_stage(false, 5, |_| panic!()), 5);
    assert_eq!(trust_stage(true, 5, |x| x + 1), 6);
    assert_eq!(cargo_directory(b"/a/bin/cargo"), 6);
    assert_eq!(cargo_directory(b"cargo"), 5);
    assert_eq!(cargo_directory(b"/cargo"), 0);
    let mut tools = vec![("tool", None)];
    append_sdk(&mut tools, None);
    append_sdk(&mut tools, Some((1, 2)));
    assert_eq!(
        tools,
        [("tool", None), ("cargo", Some(1)), ("rustc", Some(2))]
    );
    assert!(
        publish_link(
            binding(true, true, true),
            || panic!(),
            || panic!(),
            || panic!()
        )
        .is_ok()
    );
    assert!(
        matches!(publish_link(binding(false,false,true),||"occupied".into(),||panic!(),||panic!()),Err(Failure::Error(s)) if s=="occupied")
    );
    assert!(matches!(
        publish_link(
            binding(false, false, false),
            || panic!(),
            || Err(Failure::Child(7)),
            || panic!()
        ),
        Err(Failure::Child(7))
    ));
    assert!(matches!(
        publish_link(
            binding(true, false, true),
            || panic!(),
            || panic!(),
            || Err(Failure::Child(8))
        ),
        Err(Failure::Child(8))
    ));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn batch_resolution_keeps_the_suffix_pending_and_rejects_active_links() {
    use policy::ci_batch::*;
    let mut stack = vec![(1, None)];
    assert_eq!(
        schedule_link(&mut stack, 2, None, |_| panic!(), || panic!()),
        Ok(Some(2))
    );
    assert_eq!(
        schedule_link(&mut stack, 3, Some(4), |link| *link == 3, || 5),
        Ok(None)
    );
    assert_eq!(stack, [(1, None), (5, Some(3)), (4, None)]);
    assert_eq!(resume_path(&mut stack, |_| panic!()), Some(4));
    assert_eq!(
        schedule_link(&mut stack, 3, Some(4), |_| false, || 6),
        Err(3)
    );
    assert_eq!(stack, [(1, None), (5, Some(3))]);
    let mut retired = None;
    assert_eq!(resume_path(&mut stack, |p| retired = Some(p)), Some(5));
    assert_eq!(retired, Some(3));
    assert_eq!(resume_path(&mut stack, |_| panic!()), Some(1));
    assert_eq!(resume_path(&mut stack, |_| panic!()), None);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn batch_recipe_keeps_unclosed_queries_and_fragments_and_stops_at_one_refresh() {
    use policy::ci_batch::*;
    let mut out = Vec::new();
    assert_eq!(refresh_segment(&mut out, b"unclosed", None, b"id"), None);
    assert_eq!(out, b"unclosed");
    for (line, asset, refresh) in [
        (&b"url=none rest"[..], None, false),
        (&b"url=file?x rest"[..], Some(&b"file?x"[..]), false),
        (&b"url=file#x rest"[..], Some(&b"file#x"[..]), false),
        (&b"url=file rest"[..], Some(&b"file"[..]), true),
    ] {
        out.clear();
        let end = line.len() - 5;
        let next = refresh_segment(
            &mut out,
            line,
            Some(RecipeMatch {
                prefix: &line[..4],
                after_prefix: &line[4..],
                through_url: &line[..end],
                after_url: &line[end..],
                asset,
            }),
            b"id",
        );
        if refresh {
            assert_eq!(next, None);
            assert_eq!(out, b"url=file?request=id rest");
        } else {
            assert_eq!(next, Some(&line[4..]));
            assert_eq!(out, b"url=");
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn template_policy_rejects_invalid_inputs_before_publishing() {
    use chrono_host_bootstrap::template::*;
    assert_eq!(
        admitted_origin(false, "org/repo", || "invalid".into()),
        Err("invalid".into())
    );
    assert_eq!(
        admitted_origin(true, "org/repo", || panic!()),
        Ok("org/repo")
    );
    assert_eq!(event_path::<u8, _>(false, || panic!()), None);
    assert_eq!(event_path(true, || Some(2)), Some(2));
    let mut appended = Vec::new();
    for (matched, present) in [(false, false), (true, true), (true, false)] {
        bind_check(
            "check",
            false,
            matched,
            present,
            || "empty",
            |s| appended.push(s),
        )
        .unwrap();
    }
    assert_eq!(appended, ["check"]);
    assert_eq!(
        bind_check("", true, false, false, || "empty", |_| panic!()),
        Err("empty")
    );
    assert_eq!(check_output(true, false, || "pr".into()), Err("pr".into()));
    assert_eq!(
        check_output(false, true, || "answers".into()),
        Err("answers".into())
    );
    assert_eq!(check_output(false, false, || panic!()), Ok(()));
    assert_eq!(
        publish_setup::<u8, _, _>(Err("plan"), |_| panic!()),
        Err("plan")
    );
    assert_eq!(
        publish_setup(Ok(vec![1, 2]), |rows| {
            assert_eq!(rows, [1, 2]);
            Err("commit")
        }),
        Err("commit")
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn template_direct_and_platform_workflows_do_not_fall_through() {
    use chrono_host_bootstrap::template::*;
    assert_eq!(when_present::<_, u8, _>(None::<u8>, |_| panic!()), Ok(()));
    assert_eq!(when_present(Some(7), |n| Err(n)), Err(7));
    assert_eq!(
        load_policies(
            ConfigKind::Direct,
            "root",
            |t| Err(t.into()),
            |_| panic!(),
            || panic!()
        ),
        Err("root".into())
    );
    assert_eq!(
        load_policies(
            ConfigKind::Platforms,
            "map",
            |_| panic!(),
            |t| Err(t.into()),
            || panic!()
        ),
        Err("map".into())
    );
    assert_eq!(
        load_policies(
            ConfigKind::Missing,
            (),
            |_| panic!(),
            |_| panic!(),
            || panic!()
        ),
        Err("missing platform configurations".into())
    );
    assert_eq!(
        load_policies(
            ConfigKind::Unsupported,
            (),
            |_| panic!(),
            |_| panic!(),
            || "schema".into()
        ),
        Err("schema".into())
    );
    assert_eq!(
        require_target(None),
        Err("source template requires a registered workflow target".into())
    );
    assert_eq!(require_target(Some("dev".into())), Ok("dev".into()));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn template_lookup_returns_native_errors_or_the_original_shell_status() {
    use chrono_host_bootstrap::template::*;
    assert_eq!(
        entry_failure::<_, u8, _, _, _, _>("cmd", None, |_| panic!(), |_, _, _| panic!(), || "io"),
        Err("io")
    );
    assert_eq!(
        entry_failure(
            "cmd",
            lookup_failure(true, false, true, true, true),
            |p| {
                assert_eq!(*p, "cmd");
                Some("/cmd")
            },
            |p, r, c| (p, r, c),
            || "io"
        ),
        Ok(("/cmd", "Permission denied", 1))
    );
    assert_eq!(
        entry_failure(
            "cmd",
            lookup_failure(true, false, true, true, true),
            |_| None,
            |p, r, c| (p, r, c),
            || "io"
        ),
        Ok(("cmd", "Permission denied", 1))
    );
    assert_eq!(
        entry_failure(
            "cmd",
            lookup_failure(true, true, false, false, true),
            |_| panic!(),
            |p, r, c| (p, r, c),
            || "io"
        ),
        Ok(("cmd", "not found", 127))
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn template_optional_recipe_and_component_inputs_preserve_failure() {
    use chrono_host_bootstrap::template::*;
    assert!(storage_link_rows(false).is_none());
    assert_eq!(storage_link_rows(true).unwrap().1[2], (true, false));
    assert_eq!(configure_path(2, None::<u8>, |_, _| panic!()), 2);
    assert_eq!(configure_path(2, Some(3), |a, b| a + b), 5);
    assert_eq!(filter_names(false, || panic!(), || "each"), "each");
    assert_eq!(refresh_command(1, None::<u8>, |_, _| panic!(), |c| c), 1);
    assert_eq!(
        refresh_command(
            1,
            Some(2),
            |c, f| pipeline(Ok(c), Err::<u8, _>(f)),
            |_| panic!()
        ),
        Err(2)
    );
    assert_eq!(component_directory(false, Some(7), 3), 3);
    assert_eq!(component_directory(true, None, 3), 3);
    assert_eq!(component_directory(true, Some(7), 3), 7);
    assert_eq!(optional_step::<_, u8, _>(None::<u8>, |_| panic!()), Ok(0));
    assert_eq!(optional_step(Some(31), |line| Err(line)), Err(31));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn template_manager_and_refresh_stop_on_the_original_status() {
    use chrono_host_bootstrap::template::*;
    assert_eq!(
        start_manager(Manager::Reject, 7, |_| panic!()),
        Err("Install mise and run mise trust in the checkout".into())
    );
    assert_eq!(start_manager(Manager::Stage, 7, |_| panic!()), Ok(Ok(7)));
    assert_eq!(start_manager(Manager::Existing, 7, |v| Ok(v)), Ok(Err(7)));
    assert_eq!(
        optional_refresh::<_, u8, _>(None::<u8>, |_| panic!()),
        Ok(Ok(false))
    );
    let decision = optional_refresh(Some(9), |code| {
        stage_after_refresh(Ok::<_, u8>(code), || panic!(), true)
    })
    .unwrap();
    assert_eq!(refreshed_manager(decision, 1, |_| panic!()), Ok(Err(9)));
    assert_eq!(
        refreshed_manager(Ok(true), 1, |_| Err("install".into())),
        Err("install".into())
    );
    assert_eq!(refreshed_manager(Ok(false), 1, |_| panic!()), Ok(Ok(1)));
    assert_eq!(manager_asset(Some(3), || panic!()), Ok::<_, u8>(3));
    assert_eq!(manager_asset(None::<u8>, || Err(5)), Err(5));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn template_stage_and_permissions_preserve_shell_and_native_errors() {
    use chrono_host_bootstrap::template::*;
    assert_eq!(
        stage_location::<_, u8, _, _, _>(
            None::<u8>,
            false,
            true,
            || panic!(),
            |_| panic!(),
            |_| panic!()
        ),
        Err("RUNNER_TEMP: parameter not set".into())
    );
    assert_eq!(
        stage_location::<_, u8, _, _, _>(None::<u8>, true, false, || 2, |_| panic!(), |_| panic!()),
        Ok(Err(2))
    );
    assert_eq!(
        stage_location(Some(9), false, false, || panic!(), |_| panic!(), Ok),
        Ok(Ok(9))
    );
    assert_eq!(
        stage_location::<_, u8, _, _, _>(
            Some(9),
            false,
            true,
            || panic!(),
            |n| accept_stage(false, n, || panic!()),
            |_| panic!()
        ),
        Ok(Err(9))
    );
    assert_eq!(
        accept_stage::<u8, _, _>(true, 0, || Err("bad path")),
        Err("bad path")
    );
    assert_eq!(
        set_manager_mode(false, || panic!(), || Err("mode")),
        Err("mode")
    );
    assert_eq!(
        set_manager_mode::<u8, _, _>(true, || Ok(47), || panic!()),
        Ok(47)
    );
    assert_eq!(active_line(false, 7, 8), 7);
    assert_eq!(active_line(true, 7, 8), 8);
    assert_eq!(
        export_directory(true, false, true, None, || Some("cwd")),
        Some("cwd")
    );
    assert_eq!(
        export_directory(true, true, true, Some("stage"), || panic!()),
        Some("stage")
    );
    assert_eq!(request_url("file".into(), false, "id"), "file");
    assert_eq!(request_url("file".into(), true, "id"), "file?request=id");
    assert_eq!(download_flags(true, "file"), ["-fsSL", "file", "-o"]);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn template_fixed_tool_failures_never_fall_back_to_manager() {
    use chrono_host_bootstrap::template::*;
    assert!(fixed_selection(false, true, || panic!()));
    assert!(!fixed_selection(true, true, || false));
    assert_eq!(tool_declaration(None, || panic!()), Ok(("", "")));
    assert_eq!(
        tool_declaration(Some(("-bad", "VAR")), || "invalid".into()),
        Err("invalid".into())
    );
    assert_eq!(
        link_source::<u8, _, _>(true, true, || Err("missing".into()), || panic!()),
        Err("missing".into())
    );
    assert_eq!(
        link_source(false, true, || panic!(), || Ok(Ok(7))),
        Ok(Ok(7))
    );
    assert_eq!(
        missing_output(
            Some((17, true)),
            None,
            true,
            |n| {
                assert_eq!(n, 17);
                1
            },
            || panic!()
        ),
        Ok(0)
    );
    assert_eq!(
        missing_output(Some((17, false)), None, true, |_| 1, || panic!()),
        Ok(1)
    );
    assert_eq!(
        missing_output(
            None,
            Some(53),
            false,
            |n| {
                assert_eq!(n, 53);
                2
            },
            || panic!()
        ),
        Ok(2)
    );
    assert_eq!(
        missing_output(None, None, false, |_| panic!(), || "missing".into()),
        Err("missing".into())
    );
    assert_eq!(
        admit_fixed(FixedTool::Invalid, 7, || "invalid".into(), || panic!()),
        Err("invalid".into())
    );
    assert_eq!(
        admit_fixed(FixedTool::NotExecutable, 7, || panic!(), || {}),
        Ok(Err(1))
    );
    assert_eq!(
        admit_fixed(FixedTool::Use, 7, || panic!(), || panic!()),
        Ok(Ok(7))
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn template_early_zero_still_stops_compiler_binding() {
    use chrono_host_bootstrap::template::*;
    assert_eq!(compiler_link::<u8, _>(false, 0, || panic!()), Ok(0));
    assert_eq!(compiler_link(true, 0, || Err(10)), Err(10));
    assert_eq!(fixed_temp(None::<u8>, true, || 2), Ok(Err(2)));
    assert_eq!(
        fixed_temp(None::<u8>, false, || panic!()),
        Err("RUNNER_TEMP: parameter not set".into())
    );
    assert_eq!(
        publish_path(Ok::<_, u8>(7), Some(1), |_| panic!()),
        Ok(Some(7))
    );
    assert_eq!(publish_path(Ok(0), Some(1), |p| Err(p)), Err(1));
    assert_eq!(
        publish_path(Ok::<_, u8>(0), Some(2), |p| Ok(p)),
        Ok(Some(2))
    );
    assert_eq!(path_diagnostic(true, true, "file"), (1, "", "file"));
    assert_eq!(
        path_diagnostic(false, true, "file"),
        (2, "cannot create ", "Directory nonexistent")
    );
    assert_eq!(
        finish_links(Ok::<_, u8>(Some(0)), Some(1), |_| panic!(), || panic!()),
        Ok(0)
    );
    assert_eq!(
        finish_links(Err(9), Some(1), |_| panic!(), || panic!()),
        Err(9)
    );
    assert_eq!(
        finish_links(Ok::<_, u8>(None), Some(23), Ok, || panic!()),
        Ok(23)
    );
    let mut done = false;
    assert_eq!(
        finish_links(Ok::<_, u8>(None), Some(0), Ok, || done = true),
        Ok(0)
    );
    assert!(done);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_recipe_errors_and_split_dispatch_preserve_precedence() {
    use policy::component_check::*;
    assert_eq!(
        component_recipe(Mode::Usage, Err::<u8, _>("decode"), |_| panic!()),
        Err(RecipeError::Usage)
    );
    assert_eq!(
        component_recipe(Mode::Native, Err::<u8, _>("decode"), |_| panic!()),
        Err(RecipeError::Decode("decode"))
    );
    assert_eq!(
        component_recipe(Mode::Usage, Ok::<_, u8>(7), |_| false),
        Err(RecipeError::Incompatible)
    );
    assert_eq!(
        run_component(
            Err(true),
            || panic!(),
            || panic!(),
            || panic!(),
            || 9,
            || panic!()
        ),
        9
    );
    assert_eq!(
        run_component(
            Err(false),
            || panic!(),
            || panic!(),
            || panic!(),
            || panic!(),
            || {}
        ),
        2
    );
    assert_eq!(
        run_component(
            Ok(Mode::Native),
            || panic!(),
            || panic!(),
            || 17,
            || panic!(),
            || panic!()
        ),
        17
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_install_does_not_fall_back_after_a_managed_failure() {
    use policy::component_check::*;
    use policy::managed_check::Installer;
    assert_eq!(
        run_local(
            LocalStep::Install,
            Some(31),
            |code| code,
            || panic!(),
            || panic!()
        ),
        31
    );
    assert_eq!(
        run_local(LocalStep::Run, Some(1), |_| panic!(), || panic!(), || 17),
        17
    );
    assert_eq!(
        install_with::<u8, _, _, _, _>(
            Installer::Missing,
            || panic!(),
            || panic!(),
            || {},
            |_| panic!()
        ),
        1
    );
    assert_eq!(
        install_with(
            Installer::Hosted,
            || 8,
            || panic!(),
            || panic!(),
            |code| code
        ),
        8
    );
    assert_eq!(
        install_with(Installer::Mise, || panic!(), || 9, || panic!(), |code| code),
        9
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_selection_keeps_the_program_on_library_failure() {
    use policy::component_check::*;
    let (mut program, mut library) = (1, 2);
    assert_eq!(choose_library(1, Some(3), |a, b| a + b, |_| panic!()), 4);
    assert_eq!(save_library(None::<u8>, |_| panic!(), || 5), 5);
    assert_eq!(save_candidate(Err(10), &mut program, &mut library), 10);
    assert_eq!((program, library), (1, 2));
    assert_eq!(
        save_candidate(Ok((3, Err(11))), &mut program, &mut library),
        11
    );
    assert_eq!((program, library), (3, 2));
    assert_eq!(
        save_candidate(Ok((4, Ok(5))), &mut program, &mut library),
        0
    );
    assert_eq!((program, library), (4, 5));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_native_plan_passes_the_exact_state_and_status_to_its_consumer() {
    use policy::component_check::*;
    assert_eq!(
        execute_plan(
            1,
            NativePlan::<u8, _>::Candidate(7),
            |_, _| panic!(),
            |s, first| {
                assert!(first);
                (s + 1, 11)
            },
            |_, _| panic!(),
            |s, plan, code| {
                assert_eq!((s, plan, code), (2, 7, 11));
                code
            },
            |_, _| panic!()
        ),
        11
    );
    assert_eq!(
        execute_plan(
            1,
            NativePlan::<u8, u8>::Dependencies(false),
            |_, _| panic!(),
            |_, _| panic!(),
            |s, each| {
                assert!(!each);
                (s, 12)
            },
            |_, _, _| panic!(),
            |s, code| s + code
        ),
        13
    );
    assert_eq!(
        execute_plan(
            1,
            NativePlan::<u8, u8>::Registration(14),
            |_, r| r,
            |_, _| panic!(),
            |_, _| panic!(),
            |_, _, _| panic!(),
            |_, _| panic!()
        ),
        14
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_receipt_dispatch_keeps_missing_source_and_diagnostics_distinct() {
    use policy::component_check::*;
    use policy::managed_check::{Dispatch, ProofMode, Receipt};
    assert_eq!(
        receipt_command(Receipt::<u8>::Missing, |_, _| panic!(), |_, _| panic!()),
        None
    );
    assert_eq!(
        receipt_command(
            Receipt::Run(3),
            |cmd, r| {
                assert_eq!(cmd, "run-compiler-proof");
                r
            },
            |_, _| panic!()
        ),
        Some(3)
    );
    assert_eq!(
        receipt_command(
            Receipt::<u8>::Project,
            |_, _| panic!(),
            |cmd, p| {
                assert_eq!(cmd, "collect-compiler-proof");
                collect_command(p, 4, |s| s, |_| panic!())
            }
        ),
        Some(4)
    );
    assert_eq!(
        receipt_command(
            Receipt::<u8>::Collect,
            |_, _| panic!(),
            |_, p| collect_command(p, 5, |_| panic!(), |s| s)
        ),
        Some(5)
    );
    assert_eq!(
        report_receipt(
            ProofMode::CandidateRun,
            true,
            17,
            || panic!(),
            || panic!(),
            || panic!()
        ),
        17
    );
    assert_eq!(
        report_receipt(
            ProofMode::CacheRun,
            false,
            17,
            || {},
            || panic!(),
            || panic!()
        ),
        1
    );
    assert_eq!(
        report_receipt(ProofMode::Collect, true, 8, || panic!(), || {}, || panic!()),
        1
    );
    assert_eq!(
        report_receipt(
            ProofMode::Collect,
            false,
            8,
            || panic!(),
            || panic!(),
            || {}
        ),
        1
    );
    assert_eq!(
        split_dispatch(
            Dispatch::MissingScratch,
            || panic!(),
            || panic!(),
            || 1,
            || panic!(),
            || panic!()
        ),
        1
    );
    assert_eq!(
        split_dispatch(
            Dispatch::SplitUsage,
            || panic!(),
            || {},
            || panic!(),
            || panic!(),
            || panic!()
        ),
        2
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_cli_and_owner_collection_preserve_errors() {
    use chrono_host_bootstrap::owner_proof::*;
    use policy::component_check::component_entry;
    assert_eq!(
        component_entry(b"component-check-v1", |inner| {
            assert!(!inner);
            7
        }),
        Some(7)
    );
    assert_eq!(
        component_entry(b"component-check-inner-v1", |inner| {
            assert!(inner);
            8
        }),
        Some(8)
    );
    assert_eq!(
        component_entry(b"component-check", |_| -> u8 { panic!() }),
        None
    );
    assert_eq!(
        proof_root::<u8>(&[]),
        Err("E_VERUS_COVERAGE: missing proof root")
    );
    assert_eq!(proof_root(&[3, 4]), Ok(&3));
    assert_eq!(
        publish_proof(Err::<u8, _>("proof"), |_| panic!()),
        Err("proof")
    );
    assert_eq!(
        publish_proof(Ok("report"), |r| {
            assert_eq!(r, "report");
            Err("write")
        }),
        Err("write")
    );
    let args = proof_arguments("src/lib.rs", "work/proof.rlib");
    assert_eq!(
        args[7],
        "--emit=link=work/proof.rlib,dep-info=work/proof.rlib.d"
    );
    assert_eq!(args[8], "src/lib.rs");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn owner_receipt_rejects_changed_dependency_before_reading_report() {
    use chrono_host_bootstrap::owner_proof::*;
    assert_eq!(
        collect_original(
            true,
            ("lib".into(), 7),
            || Ok(("lib".into(), 7)),
            ("dep".into(), 5),
            || Ok(("dep".into(), 6)),
            ("err".into(), 0),
            || panic!(),
            ("report".into(), 4),
            || panic!(),
            |_| panic!(),
            "identity".into(),
            "stdout".into()
        ),
        Err("identity".into())
    );
    assert_eq!(
        invocation(
            "p",
            "p",
            true,
            "verus",
            "verus",
            &vec![],
            &vec![],
            "root",
            Some("root"),
            9,
            0,
            "tool",
            || panic!(),
            true,
            true
        ),
        Ok(false)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn owner_construction_stops_on_the_first_difference_or_missing_tool() {
    use chrono_host_bootstrap::owner::*;
    assert_eq!(
        reuse_or_build::<u8, u8, _, _>(Err("query".into()), || panic!(), |_| panic!()),
        Err("query".into())
    );
    assert_eq!(
        reuse_or_build(Ok(Some(4)), || panic!(), |_| Err::<u8, _>("stage".into())),
        Err("stage".into())
    );
    assert_eq!(reuse_or_build(Ok(None::<u8>), || 1, |_| panic!()), Ok(1));
    let first = first_difference(&["projects", "versions", "environment"], |f| match f {
        "projects" => true,
        "versions" => false,
        _ => panic!(),
    });
    assert_eq!(require_same(first, str::to_string), Err("versions".into()));
    assert_eq!(
        reuse_row(None::<u8>, |_| panic!(), |_| panic!()),
        Err("owner construction is missing a declared operation".into())
    );
    assert_eq!(
        reuse_row(Some(7), |_| false, |_| "tool".into()),
        Err("tool".into())
    );
    assert_eq!(reuse_row(Some(7), |_| true, |_| panic!()), Ok(7));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn owner_fixed_source_errors_cannot_fall_back_or_skip_installed_files() {
    use chrono_host_bootstrap::owner::*;
    assert_eq!(
        stage_inputs(
            Some(("commit", "tree")),
            |c, t| {
                assert_eq!((c, t), ("commit", "tree"));
                Err::<u8, _>("read".into())
            },
            || panic!()
        ),
        Err("read".into())
    );
    assert_eq!(stage_inputs(None, |_, _| panic!(), || 3), Ok(3));
    assert_eq!(
        stage_declaration(false, || panic!()),
        Err("owner stage declaration differs")
    );
    assert!(stage_declaration(true, || false).is_err());
    assert_eq!(
        installed_files(false, 3, |_| panic!()),
        Err("selected owner original installed set differs".into())
    );
    assert_eq!(
        installed_files(true, 3, |i| match i {
            0 => Ok(true),
            1 => Ok(false),
            _ => panic!(),
        }),
        Err("selected owner original installed bytes differ".into())
    );
    assert_eq!(
        installed_files(true, 2, |i| match i {
            0 => Err("read".into()),
            _ => panic!(),
        }),
        Err("read".into())
    );
    assert_eq!(installed_files(true, 2, |_| Ok(true)), Ok(()));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_sources_keep_native_failures_and_the_selected_program() {
    use policy::component_check::*;
    let mut program = 7;
    remember_program(false, &mut program, || panic!());
    remember_program(true, &mut program, || None);
    assert_eq!(program, 7);
    remember_program(true, &mut program, || Some(8));
    assert_eq!(program, 8);
    assert_eq!(
        source_status(0, Some("closure"), false, "fallback", |_| panic!()),
        0
    );
    assert_eq!(source_status(17, None, true, "fallback", |_| panic!()), 17);
    assert_eq!(
        source_status(17, Some("closure"), false, "fallback", |s| {
            assert_eq!(s, "closure");
            1
        }),
        1
    );
    assert_eq!(
        native_action(
            3,
            Step::CheckSources,
            |_, _| panic!(),
            |_| panic!(),
            |_, _| panic!(),
            |_| panic!(),
            |_| panic!(),
            |_| panic!(),
            |s| s
        ),
        3
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_phase_checks_sources_before_receipts_and_keeps_link_errors() {
    use policy::component_check::*;
    use policy::managed_check::PhaseStep;
    assert_eq!(
        phase_action(
            5,
            PhaseStep::Sources,
            |_| panic!(),
            |_| panic!(),
            |n, s| {
                assert!(matches!(s, Step::CheckSources));
                n
            },
            |_| panic!(),
            |_| panic!(),
            |_| panic!(),
            |_| panic!()
        ),
        5
    );
    assert_eq!(
        phase_action(
            8,
            PhaseStep::Receipts,
            |_| panic!(),
            |_| panic!(),
            |_, _| panic!(),
            |_| panic!(),
            |_| panic!(),
            |_| panic!(),
            |n| n
        ),
        8
    );
    let mut error = None;
    assert!(link_observation(Err(7), |code| error = Some(code)).is_empty());
    assert_eq!(error, Some(7));
    assert_eq!(
        link_observation(Ok::<_, u8>(b"target".to_vec()), |_| panic!()),
        b"target"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn report_query_never_enters_component_mode() {
    assert_eq!(
        policy::component_check::component_entry(b"original-report-v1", |_| -> u8 { panic!() }),
        None
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn archive_inputs_and_metadata_fail_before_fetch() {
    use chrono_host_bootstrap::download::{archive_record, observe_archive};
    let hash = "f".repeat(64);
    let record = Some((hash.as_str(), "archive"));
    assert_eq!(
        archive_record(record, b"https://host").unwrap(),
        record.unwrap()
    );
    assert_eq!(
        archive_record(None, b"https://host"),
        Err("archive checksum requires one SHA256 and path record")
    );
    assert!(archive_record(record, b"http://host").is_err());
    assert!(archive_record(Some(("bad", "archive")), b"https://host").is_err());
    assert_eq!(
        observe_archive::<u8, _, _>(Err((false, 13)), || panic!()),
        Err(13)
    );
    assert_eq!(
        observe_archive::<u8, _, _>(Err((true, 2)), || panic!()),
        Ok(None)
    );
    assert_eq!(observe_archive::<u8, _, _>(Ok(()), || Err(7)), Err(7));
    assert_eq!(observe_archive(Ok(()), || Ok::<_, u8>(4)), Ok(Some(4)));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn checkout_summary_is_bound_to_the_validated_bytes() {
    use chrono_host_bootstrap::report_query::checkout_report;
    assert_eq!(
        checkout_report::<u8, _, _>(None, |_| panic!(), |_| panic!()).unwrap_err(),
        "missing bootstrap report path"
    );
    assert_eq!(
        checkout_report::<u8, _, _>(Some("p"), |_| Err("read".into()), |_| panic!()).unwrap_err(),
        "read"
    );
    let read = |path: &str| {
        assert_eq!(path, "state");
        Ok(vec![4u8, 9])
    };
    assert_eq!(
        checkout_report::<u8, _, _>(Some("state"), read, |_| Err("invalid".into())).unwrap_err(),
        "invalid"
    );
    assert_eq!(
        checkout_report(Some("state"), read, |bytes| {
            assert_eq!(bytes, [4, 9]);
            Ok(5)
        })
        .unwrap(),
        (vec![4, 9], 5)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn upgrade_checks_reuse_before_constructing_or_replacing_the_owner() {
    use chrono_host_bootstrap::lifecycle::*;
    assert!(upgrade_schema("chrono-bootstrap-owner-upgrade/v1").is_ok());
    assert!(upgrade_schema("chrono-bootstrap-owner-upgrade/v2").is_err());
    assert_eq!(
        existing_report::<u8, u8, _, _>(false, || panic!(), |_| panic!()),
        Ok(false)
    );
    for identity in [None, Some((false, true)), Some((true, false))] {
        assert_eq!(
            existing_report(true, || Ok::<_, u8>((7, identity)), |_| panic!()),
            Ok(false)
        );
    }
    let matched = || Ok((9, Some((true, true))));
    let denied = existing_report(true, matched, |n| Err(n));
    assert_eq!(upgrade_unless_current(denied, || panic!()), Err(9));
    let valid = existing_report(true, matched, |_| Ok(()));
    assert_eq!(upgrade_unless_current(valid, || panic!()), Ok(()));
    assert_eq!(upgrade_unless_current(Ok(false), || Err(8)), Err(8));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn stage_receipt_must_be_on_the_last_nonempty_line() {
    use chrono_host_bootstrap::lifecycle::*;
    assert_eq!(
        stage_payload(final_line(b"log\nchrono-owner-stage-result {}\n\n")).unwrap(),
        b"{}"
    );
    for bytes in [
        &b""[..],
        b"\n\n",
        b"chrono-owner-stage-result {}\nnoise\n",
        b" chrono-owner-stage-result {}",
    ] {
        assert_eq!(
            stage_payload(final_line(bytes)),
            Err("construction lacks its original stage result")
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn upgrade_completion_retains_the_primary_exit_and_diagnostic() {
    use chrono_host_bootstrap::{construction::BuildFailure, lifecycle::*};
    assert_eq!(announce_attempt::<u8, _>(false, || panic!()), Ok(()));
    assert_eq!(announce_attempt(true, || Err(7)), Err(7));
    close_attempt(None::<u8>, Ok(()), |_, _, _| panic!(), || panic!()).unwrap();
    let failure = BuildFailure {
        message: "deploy".into(),
        exit_code: Some(19),
    };
    let error = close_attempt(
        Some(7),
        Err(failure),
        |ticket, status, outcome| {
            assert_eq!((ticket, status), (7, "failed"));
            assert_eq!(outcome.as_ref().unwrap_err().message, "deploy");
            Err("retention".into())
        },
        || None,
    )
    .unwrap_err();
    assert_eq!(error.exit_code, Some(19));
    assert_eq!(error.message, "deploy; owner attempt retention: retention");
    let error = close_attempt(
        Some(4),
        Ok(()),
        |_, status, outcome| {
            assert_eq!(status, "completed");
            assert!(outcome.is_ok());
            Err("completion".into())
        },
        || None,
    )
    .unwrap_err();
    assert_eq!(error.message, "completion");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn signal_observations_preserve_termination_and_release_parent_interrupt() {
    use policy::component_check::*;
    remember_signal(
        2,
        2,
        |old, new| assert_eq!((old, new), (0, 2)),
        |_| panic!(),
    );
    remember_signal(15, 2, |_, _| panic!(), |n| assert_eq!(n, 15));
    assert_eq!(
        observe_signal(2, None, |p, s| assert_eq!((p, s), (2, 0))),
        0
    );
    assert_eq!(observe_signal(15, Some(2), |_, _| panic!()), 15);
    assert_eq!(observe_signal(2, Some(2), |_, _| panic!()), 2);
    assert_eq!(finish_signal(8, 0, |_| panic!()), 8);
    let raised = std::cell::Cell::new(0);
    assert_eq!(finish_signal(0, 15, |n| raised.set(n)), 143);
    assert_eq!(raised.get(), 15);
    assert_eq!(signal_result(-1, || 13), Err(13));
    let mut saved = vec![];
    save_handler(&mut saved, 2, Ok::<_, u8>(None)).unwrap();
    save_handler(&mut saved, 1, Ok::<_, u8>(Some(8))).unwrap();
    assert_eq!(save_handler(&mut saved, 15, Err(9)), Err(9));
    assert_eq!(saved, [(1, 8)]);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn foreground_signal_report_keeps_status_and_skips_cleanup_observation() {
    use policy::component_check::*;
    let events = std::cell::RefCell::new(Vec::new());
    let result = foreground(Ok(8u8), Some(true), false, false);
    assert_eq!(
        report_foreground(
            result,
            |_| events.borrow_mut().push(1),
            |_| Some("term"),
            |_| panic!(),
            |_| events.borrow_mut().push(2),
            |c| c
        ),
        8
    );
    assert_eq!(*events.borrow(), [1, 2]);
    let result = foreground(Ok(3u8), Some(false), false, true);
    assert_eq!(
        report_foreground(
            result,
            |_| panic!(),
            |_| Some("term"),
            |label| assert_eq!(label, "term"),
            |_| panic!(),
            |c| c
        ),
        3
    );
    assert_eq!(
        report_foreground::<u8, u8, _, _, _, _, _>(
            Err(127),
            |_| panic!(),
            |_| panic!(),
            |_| panic!(),
            |_| panic!(),
            |_| panic!()
        ),
        127
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn directory_creation_stops_before_claim_and_retention_keeps_status() {
    use policy::component_check::*;
    assert_eq!(
        with_location(Err::<u8, _>(4), |_| panic!(), |_, _: u8| panic!(), |e| e),
        4
    );
    assert_eq!(
        with_location(Ok(3), |_| Err(8), |_, _: u8| panic!(), |e| e),
        8
    );
    assert_eq!(
        allocate_directory(7, || panic!(), || panic!(), |_: u8, _: u8| panic!()),
        7
    );
    assert_eq!(
        allocate_directory(0, || Err(9), || panic!(), |_: u8, _: u8| panic!()),
        9
    );
    let failed = temporary_output(Ok((false, 11, 4)), |_: u8| panic!());
    assert_eq!(
        allocate_directory(0, || Ok(2), || failed, |_, _| panic!()),
        11
    );
    let ready = temporary_output(Ok((true, 0, 4)), |_: u8| panic!());
    assert_eq!(
        allocate_directory(0, || Ok(2), || ready, |gate, path| gate + path),
        6
    );
    assert_eq!(
        directory_action(
            DirectoryStep::Retain(23),
            (),
            |_| panic!(),
            |_| panic!(),
            |_, code| code,
            |_| panic!()
        ),
        23
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_output_failures_and_dependency_sources_stay_distinct() {
    use policy::component_check::*;
    assert_eq!(redirected(Err::<u8, _>(13), |_| panic!(), |e| e), 13);
    assert_eq!(redirected(Ok::<_, u8>(7), |n| n + 1, |_| panic!()), 8);
    assert_eq!(manifest_for(true, "app", "suite"), "suite");
    assert_eq!(manifest_for(false, "app", "suite"), "app");
    assert!(package_allowed(
        PackageSource::Local(Some("app")),
        |p| p == "app",
        |_| panic!()
    ));
    assert!(!package_allowed(
        PackageSource::Local(None),
        |_| panic!(),
        |_| panic!()
    ));
    assert!(!package_allowed(
        PackageSource::Invalid,
        |_| panic!(),
        |_| panic!()
    ));
    assert!(package_allowed(
        PackageSource::Remote("registry"),
        |_| panic!(),
        |p| p == "registry"
    ));
    assert_eq!(metadata_exit(Err(27), false, || panic!(), || panic!()), 27);
    assert_eq!(metadata_exit(Ok(false), true, || {}, || panic!()), 1);
    assert_eq!(metadata_exit(Ok(false), false, || panic!(), || {}), 1);
    assert_eq!(metadata_exit(Ok(true), true, || panic!(), || panic!()), 0);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn child_bindings_respect_target_isolation_offline_and_export_activation() {
    use policy::component_check::*;
    assert_eq!(
        command_bindings(true, true, "shared", Some("cli"), false),
        (None, Some("true"), None)
    );
    assert_eq!(
        command_bindings(false, false, "shared", Some("cli"), true),
        (Some("shared"), None, Some("cli"))
    );
    assert_eq!(command_setting(7, None::<u8>, |_, _| panic!()), 7);
    assert_eq!(command_setting(7, Some(8), |s, t| s + t), 15);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn producer_claims_paths_and_reads_stderr_only_after_stdout() {
    use chrono_host_bootstrap::original::*;
    assert_eq!(
        register_input("p", || false).unwrap_err(),
        "duplicate original producer input: p"
    );
    assert_eq!(
        tool_path(&"x/y".into(), false, true, || Ok("joined".into())).unwrap(),
        "joined"
    );
    assert_eq!(
        tool_path(&"/x".into(), true, true, || panic!()).unwrap(),
        "/x"
    );
    assert!(environment_entry("RUSTC", None, "").is_err());
    execution_streams(
        true,
        || 0,
        1,
        |s| Ok(s + 1),
        |s| {
            assert_eq!(s, 2);
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(
        execution_streams(false, || 8, (), |_| panic!(), |_| panic!()),
        Err(8)
    );
    assert_eq!(
        execution_streams(true, || 0, (), |_| Err(9), |_| panic!()),
        Err(9)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn shared_transfer_stops_before_reobservation_and_rejects_collisions() {
    use chrono_host_bootstrap::{
        construction::{BuildFailure, ConstructionSteps},
        shared::*,
    };
    struct Build(Vec<usize>);
    impl ConstructionSteps<BuildFailure> for Build {
        fn run(&mut self, n: usize) -> Result<(), BuildFailure> {
            self.0.push(n);
            if n == 1 { Err("first".into()) } else { Ok(()) }
        }
    }
    let mut steps = Build(vec![]);
    assert!(produce_profiles(true, 3, &mut steps, || panic!()).is_err());
    assert!(steps.0.is_empty());
    assert_eq!(
        produce_profiles(false, 3, &mut steps, || panic!())
            .unwrap_err()
            .message,
        "first"
    );
    assert_eq!(steps.0, [0, 1]);
    assert!(produce_profiles(false, 0, &mut steps, || Ok(false)).is_err());
    assert!(build_enabled(false, || panic!()).is_ok());
    assert!(destination(true, || false).is_err());
    assert!(destination(false, || panic!()).is_ok());
    assert!(profile_binding("a", "b", "x", "x", || panic!()).is_err());
    assert!(profile_binding("a", "a", "x", "x", || false).is_err());
    assert_eq!(
        retained_status(Ok(false), true).unwrap_err(),
        "startup original process stream collision"
    );
    assert!(checked_manifest("", || panic!(), |_| panic!()).is_err());
    let expected = "a".repeat(64);
    assert_eq!(
        checked_manifest(
            &expected,
            || Ok(vec![5]),
            |b| {
                assert_eq!(b, [5]);
                expected.clone()
            }
        )
        .unwrap(),
        [5]
    );
    assert!(checked_manifest(&expected, || Ok(vec![5]), |_| "b".repeat(64)).is_err());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn cargo_receipt_rejects_unbound_reports_and_changed_inputs_before_writes() {
    use chrono_host_bootstrap::cargo_proofs::*;
    let mut pending = Some("first");
    assert_eq!(
        record_proof(&mut pending, "second", false, true, || false),
        Err("unbound verifier reports")
    );
    assert_eq!(pending, Some("first"));
    assert_eq!(
        record_proof(&mut pending, "artifact", true, true, || panic!()),
        Ok(false)
    );
    assert_eq!(
        unique_entry(Some("a"), true, || panic!(), || "duplicate"),
        Err("duplicate")
    );
    assert_eq!(
        unique_entry(None::<u8>, false, || "absent", || panic!()),
        Err("absent")
    );
    assert_eq!(
        remember_target(Some(1), 2, true, || "duplicate"),
        Err("duplicate")
    );
    assert_eq!(
        identity_row("p", |_| Ok(("digest".into(), 0)), |p| format!("empty {p}")),
        Err("empty p".into())
    );
    let mut files = vec![1];
    assert_eq!(append_outputs(&mut files, Err("missing")), Err("missing"));
    append_outputs(&mut files, Ok::<_, &str>((2, vec![3, 4]))).unwrap();
    assert_eq!(files, [1, 2, 3, 4]);
    assert_eq!(
        receipt_files(false, files, |_| panic!(), || "changed"),
        Err("changed")
    );
    let schema = "chrono-cargo-verus-root/v1";
    assert_eq!(
        archive_root(
            true,
            schema,
            true,
            1,
            true,
            false,
            || Err("path".into()),
            || panic!()
        ),
        Err("path".into())
    );
    assert_eq!(
        archive_root(
            false,
            schema,
            true,
            1,
            true,
            false,
            || panic!(),
            || panic!()
        ),
        Err("Cargo archive root declaration differs".into())
    );
    assert_eq!(
        archive_root(true, schema, true, 1, true, false, || Ok(true), || Ok(true)),
        Ok(())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn build_reuse_requires_validation_and_preserves_failure_status() {
    use chrono_host_bootstrap::proved_build::*;
    assert_eq!(compiler_status(47, |code| code), Err(47));
    assert_eq!(
        prior_for_reuse(true, None::<u8>, |_| panic!()),
        Err("E_VERUS_BUILD: fresh library has no retained original proof".into())
    );
    assert_eq!(
        prior_for_reuse(true, Some("prior"), |id| Err(id.into())),
        Err("prior".into())
    );
    assert_eq!(prior_for_reuse(false, None::<u8>, |_| panic!()), Ok(()));
    assert_eq!(cache_write::<u8, _>(true, || panic!()), Ok(()));
    assert_eq!(cache_write(false, || Err(9)), Err(9));
    assert_eq!(
        finish_directory(
            3,
            Err(7),
            false,
            |dir, result, status| {
                assert_eq!((dir, status), (3, "failed"));
                result
            },
            |_| panic!()
        ),
        Err(7)
    );
    assert_eq!(
        finish_directory(3, Ok(()), true, |_, _, status| Err(status), |_| panic!()),
        Err("recovered")
    );
    assert_eq!(
        finish_directory(3, Ok(()), false, |_, _, _| panic!(), |_| Err("close")),
        Err("close")
    );
    assert_eq!(
        next_dependency(4096, None, b"bin-", || panic!()),
        Ok((4096, false))
    );
    assert_eq!(
        next_dependency(4095, Some(b"bin-af.d"), b"bin-", || false),
        Ok((4096, false))
    );
    assert_eq!(
        next_dependency(4096, Some(b"bin-af.d"), b"bin-", || panic!()),
        Err("E_VERUS_BUILD: compiler output inventory exceeds its registered bound")
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_consumers_stop_at_first_missing_and_setup_keeps_selection_error() {
    use policy::component_check::*;
    assert_eq!(test_setup(Some(9), Some(3), |_| panic!()), 9);
    assert_eq!(test_setup(Some(0), Some(3), |id| id), 3);
    assert_eq!(test_setup(None, None::<u8>, |_| panic!()), 0);
    let calls = std::cell::RefCell::new(Vec::new());
    let mut missing = None;
    assert_eq!(
        check_consumers(
            4,
            |index| {
                calls.borrow_mut().push(index);
                [0, 2][index]
            },
            |index| missing = Some(index)
        ),
        1
    );
    assert_eq!(calls.into_inner(), [0, 1]);
    assert_eq!(missing, Some(1));
    assert_eq!(check_consumers(2, |_| 0, |_| panic!()), 0);
    assert_eq!(required_git(None::<u8>, || ()), Err(1));
    assert_eq!(
        fixture_action(
            (),
            FixtureStep::Runner,
            |_| panic!(),
            |_| panic!(),
            |_| panic!(),
            |_| Err(17)
        ),
        Err(17)
    );
    assert_eq!(
        registration_action(
            (),
            RegistrationStep::Library,
            |_| panic!(),
            |_, step| {
                assert_eq!(step, Step::SelectLibrary);
                19
            },
            |_| panic!(),
            |_| panic!(),
            |_| panic!(),
            |_| panic!(),
            |_| panic!(),
            |_| panic!()
        ),
        19
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_diagnostics_keep_truncated_tokens_and_closure_error_precedence() {
    use policy::component_check::*;
    let mut format = b"%1$s:%2$d %% %1$".as_slice();
    let mut out = Vec::new();
    while !format.is_empty() {
        let used = render_token(&mut out, &format[..token_width(format)], b"name", b"9");
        format = &format[used..];
    }
    assert_eq!(out, b"name:9 % %1$");
    let mut command = String::from("check");
    source_argument(&mut command, "a b");
    source_argument(&mut command, "c");
    assert_eq!(command, "check a b c");
    let invalid = closure_reply(7, 6, Err("pipe"), 2, || Some("invalid".to_owned())).unwrap_err();
    assert_eq!(
        closure_failure(
            invalid,
            |_| panic!(),
            || panic!(),
            |s| assert_eq!(s, "invalid")
        ),
        5
    );
    let exit = closure_reply(7, 6, Err("pipe"), 0, || panic!()).unwrap_err();
    assert_eq!(
        closure_failure(exit, |_| panic!(), || panic!(), |_| panic!()),
        6
    );
    assert_eq!(
        closure_failure(
            ClosureError::Write("pipe"),
            |e| assert_eq!(e, "pipe"),
            || panic!(),
            |_| panic!()
        ),
        1
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn admission_preserves_path_errors_and_rejects_partial_archives() {
    use chrono_host_bootstrap::{cargo_proofs::*, original::*, shared::*};
    assert_eq!(
        archive_stream(
            true,
            1,
            || Err("lexical".into()),
            9,
            8,
            || panic!(),
            "wanted"
        ),
        Err("lexical".into())
    );
    assert_eq!(
        archive_stream(true, 1, || Ok(true), 9, 8, || panic!(), "wanted"),
        Err("Cargo archive original stream differs".into())
    );
    assert_eq!(
        archive_stream(true, 1, || Ok(true), 8, 8, || "wanted".into(), "wanted"),
        Ok(())
    );
    assert!(original_stdout("a", 8, "b", 8).is_err());
    assert!(source_coverage(1, 2).is_err());
    for rows in [
        vec![Some(true)],
        vec![Some(true), None],
        vec![Some(true), Some(false)],
    ] {
        assert_eq!(
            complete_reports(&rows, 2, || "incomplete"),
            Err("incomplete")
        );
    }
    assert_eq!(
        complete_reports(&[Some(true); 2], 2, || "incomplete"),
        Ok(())
    );
    assert!(host_declaration(false).is_err());
    assert_eq!(
        host_entry("PATH", || panic!()),
        Err("invalid original producer host variable: PATH".into())
    );
    assert_eq!(
        host_entry("HOME", || Err("path".into())),
        Err("path".into())
    );
    assert!(stream_slot(false).is_err());
    assert!(tool_slot(false).is_err());
    assert_eq!(export_mode(0o777), Ok(()));
    assert!(export_mode(0).is_err());
    assert!(export_mode(0o1000).is_err());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn cache_recovery_preserves_the_first_failed_original_before_retry() {
    use chrono_host_bootstrap::proved_build::save_rejection;
    for stop in 0..=6 {
        let trace = std::cell::RefCell::new(Vec::new());
        let save = |index: usize| {
            trace.borrow_mut().push(index);
            if index == stop {
                Err(format!("failed {index}"))
            } else {
                Ok(())
            }
        };
        let result = save_rejection(
            true,
            true,
            "reason".into(),
            |reason| {
                assert_eq!(reason, "reason");
                save(0)
            },
            || save(1),
            || Some((2, vec![3, 4, 5])),
            save,
            |i| save(*i),
        );
        assert_eq!(
            trace.into_inner(),
            (0..(stop + 1).min(6)).collect::<Vec<_>>()
        );
        if stop < 6 {
            assert_eq!(result, Err(format!("failed {stop}")));
        } else {
            assert_eq!(result, Ok(()));
        }
    }
    for (fresh, allowed) in [(false, true), (true, false)] {
        assert_eq!(
            save_rejection(
                fresh,
                allowed,
                "rejected".into(),
                |_| panic!(),
                || panic!(),
                || None::<((), Vec<()>)>,
                |_| panic!(),
                |_| panic!()
            ),
            Err("rejected".into())
        );
    }
    assert_eq!(
        save_rejection(
            true,
            true,
            "missing".into(),
            |_| Ok(()),
            || Ok(()),
            || None::<((), Vec<()>)>,
            |_| panic!(),
            |_| panic!()
        ),
        Ok(())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn fixture_failure_bypasses_pending_signals_but_a_completed_command_observes_them() {
    use policy::component_check::fixture_exit;
    assert_eq!(fixture_exit(Err(127), || panic!()), 127);
    assert_eq!(fixture_exit(Ok(4), || 0), 4);
    assert_eq!(fixture_exit(Ok(4), || 15), 143);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn retained_operation_skips_lookup_and_new_execution_requires_bindings() {
    use chrono_host_bootstrap::construction::*;
    let mut log = Vec::new();
    assert_eq!(
        dispatch_operation(
            &mut log,
            Some(7),
            || panic!(),
            |log, row| log.push(row),
            |_, _: u8| Err("unexpected")
        ),
        Ok(())
    );
    assert_eq!(log, [7]);
    assert_eq!(
        dispatch_operation(
            (),
            None::<u8>,
            || 3,
            |_, _| panic!(),
            |_, method| Err(method)
        ),
        Err(3)
    );
    assert!(selected_sdk::<u8>(None).is_err());
    assert!(
        step_program::<u8, u8, _, _, _>(
            "configured",
            None,
            |_| panic!(),
            |_| panic!(),
            || panic!()
        )
        .is_err()
    );
    for (tool, expected) in [("cargo", 2), ("rustc", 3), ("other", 4)] {
        assert_eq!(
            step_program(tool, Some(2), |x| x, |x| x + 1, || Ok(4)),
            Ok(expected)
        );
    }
    let mut source = Some("old");
    assert_eq!(
        adopt_reuse::<_, u8, _>(&mut source, Err("query")),
        Err("query")
    );
    assert_eq!(source, Some("old"));
    assert_eq!(adopt_reuse(&mut source, Ok::<_, ()>((None, 8))), Ok(8));
    assert_eq!(source, None);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn selection_and_installation_keep_the_first_failure() {
    use chrono_host_bootstrap::construction::*;
    assert!(configured_parent::<u8>(None).is_err());
    assert_eq!(
        record_selection(
            (),
            Some("bindings"),
            Some("host"),
            |_, b| Err(b),
            |_, _| panic!()
        ),
        Err("bindings")
    );
    assert_eq!(
        record_selection(2, Some(3), Some(7), |n, b| Ok(n + b), |n, h| Err(n + h)),
        Err(12)
    );
    assert_eq!(
        record_selection(2, None::<u8>, Some(7), |_, _| panic!(), |n, h| Err(n + h)),
        Err(9)
    );
    assert_eq!(
        replace_target(Err("verification"), || panic!()),
        Err("verification")
    );
    assert_eq!(replace_target(Ok::<_, ()>(true), || panic!()), Ok(()));
    assert_eq!(replace_target(Ok(false), || Err("write")), Err("write"));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn publication_protects_other_generations_and_preserves_failures() {
    use chrono_host_bootstrap::construction::*;
    for (name, retain) in [
        ("run/out", false),
        ("run2/out", true),
        ("run", true),
        ("r", true),
    ] {
        assert_eq!(external_dependency(b"run", name.as_bytes()), retain);
    }
    let mut publication = Some("lease");
    assert_eq!(
        publish_after_protection(
            Err("protection"),
            &mut publication,
            |_| panic!(),
            || panic!()
        ),
        Err("protection")
    );
    assert_eq!(publication, Some("lease"));
    assert_eq!(
        publish_after_protection(Ok(()), &mut publication, |p| Err(p), || panic!()),
        Err("lease")
    );
    assert_eq!(publication, None);
    assert_eq!(
        publish_after_protection(Ok(()), &mut publication, |_| panic!(), || Err("select")),
        Err("select")
    );
    let prior = BuildFailure {
        message: "operation".into(),
        exit_code: Some(7),
    };
    let error = publication_result(Some(&prior), Err("disk".into()), |s| s).unwrap_err();
    assert_eq!(error.exit_code, Some(7));
    assert_eq!(error.message, "operation; disk");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn construction_stops_on_the_recorded_failure_before_later_operations() {
    use chrono_host_bootstrap::construction::*;
    struct Steps(Vec<usize>);
    impl ConstructionSteps<u8> for Steps {
        fn run(&mut self, i: usize) -> Result<(), u8> {
            self.0.push(i);
            match i {
                0 => Ok(()),
                1 => Err(24),
                _ => panic!(),
            }
        }
    }
    let mut steps = Steps(vec![]);
    assert_eq!(execute_ordered(0, &mut steps), Ok(()));
    assert_eq!(execute_ordered(3, &mut steps), Err(24));
    assert_eq!(steps.0, [0, 1]);
    assert!(prerequisite_start(1).is_err());
    assert_eq!(reuse_or_lookup::<_, u8, _>(Some(1), || panic!()), Err(1));
    assert_eq!(reuse_or_lookup(None::<u8>, || 2), Ok(2));
    assert!(matches!(step_source("rustc", false), Source::Unbound));
    assert!(matches!(step_source("cargo", true), Source::Cargo));
    assert!(matches!(step_source("rustc", true), Source::Rustc));
    assert!(matches!(step_source("other", true), Source::Configured));
    assert!(check_selected(false, || panic!()).is_err());
    assert!(check_selected(true, || false).is_err());
    assert!(check_selected(true, || true).is_ok());
    assert_eq!(
        configured_path::<u8, _, _, _>(None, || 1, |_| panic!()),
        Err(1)
    );
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn publication_does_not_lose_an_earlier_build_or_completion_failure() {
    use chrono_host_bootstrap::construction::*;
    assert_eq!(
        keep_installed(false, true, || 1, || panic!(), || panic!()),
        Err(1)
    );
    assert_eq!(
        keep_installed(true, true, || 1, || Err(2), || panic!()),
        Err(2)
    );
    assert_eq!(
        keep_installed(true, false, || 1, || panic!(), || panic!()),
        Ok(false)
    );
    assert_eq!(
        keep_installed(true, true, || 1, || Ok(()), || Ok(true)),
        Ok(true)
    );
    assert_eq!(
        protect_report(false, Some(4), |_| panic!(), || Err(3)),
        Ok(())
    );
    assert_eq!(
        protect_report(true, None::<u8>, |_| panic!(), || Err(3)),
        Err(3)
    );
    assert_eq!(
        protect_report(true, Some(4), |slot| Err(slot), || panic!()),
        Err(4)
    );
    assert_eq!(
        publish_selected(Some(2), true, |_| Err(8), |_| panic!()),
        Err(8)
    );
    assert_eq!(
        publish_selected(Some(2), true, |_| Ok(()), |slot| Err(slot)),
        Err(2)
    );
    assert_eq!(completion_diagnostic(false, Ok(()), || panic!()), Ok(()));
    assert_eq!(
        completion_diagnostic(true, Ok(()), || Some("diag".into())),
        Err("diag".into())
    );
    assert_eq!(
        completion_diagnostic(false, Err("publish".into()), || Some("diag".into())),
        Err("publish; diagnostic retention: diag".into())
    );
    let original = BuildFailure {
        message: "build".into(),
        exit_code: Some(48),
    };
    let failed = publication_failure(Some(&original), "report".into());
    assert_eq!(failed.exit_code, Some(48));
    assert_eq!(failed.message, "build; report");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn construction_effects_preserve_admission_and_stage_failures() {
    use chrono_host_bootstrap::construction::*;
    assert_eq!(report_parent(true, || Err::<u8, _>(1), || panic!()), Err(1));
    assert_eq!(report_parent(false, || panic!(), || Ok::<_, u8>(4)), Ok(4));
    assert_eq!(apply_if(Err(1), || panic!()), Err(1));
    assert_eq!(apply_if(Ok(false), || panic!()), Ok::<_, u8>(()));
    assert_eq!(apply_if(Ok(true), || Err(2)), Err(2));
    assert_eq!(reuse_target(false, || panic!()), Ok::<_, u8>(false));
    assert_eq!(reuse_target(true, || Err(8)), Err(8));
    assert_eq!(
        reuse_target(true, || Ok(("same".into(), "same".into()))),
        Ok::<_, u8>(true)
    );
    assert_eq!(
        reuse_target(true, || Ok(("old".into(), "new".into()))),
        Ok::<_, u8>(false)
    );
    let mut slot = Some(7);
    assert_eq!(
        store_stage(&mut slot, Err::<u8, _>(3), |_| panic!()),
        Err(3)
    );
    assert_eq!(slot, Some(7));
    assert_eq!(store_stage(&mut slot, Ok(4), |x| Err(x)), Err(4));
    assert_eq!(slot, Some(7));
    assert_eq!(
        store_stage(&mut slot, Ok(5), |x| Ok::<_, u8>(x + 1)),
        Ok(())
    );
    assert_eq!(slot, Some(6));
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn fixed_producer_rejects_ambiguous_methods_and_changed_executables() {
    use chrono_host_bootstrap::original::*;
    assert_eq!(
        fixed_source(false, None),
        Err("fixed original producer belongs to another host")
    );
    assert_eq!(
        fixed_source(true, None),
        Err("fixed original producer source is missing")
    );
    assert_eq!(
        producer_method::<u8>("build", None),
        Err("unknown original producer operation: build".into())
    );
    assert!(producer_method("build", Some(vec![1, 2])).is_err());
    assert_eq!(producer_method("build", Some(vec![2])), Ok(2));
    let hash = "a".repeat(64);
    let h = hash.as_bytes();
    assert!(producer_bindings(3, (true, true), h, h).is_err());
    assert!(producer_bindings(2, (true, false), h, h).is_err());
    assert!(producer_bindings(2, (true, true), &h[..63], h).is_err());
    assert!(producer_bindings(2, (true, true), h, h).is_ok());
    let tool = policy::Executable {
        path: "/bound".into(),
        sha256: hash.clone(),
        version: "1".into(),
    };
    assert!(producer_executable(Some(&tool), "wrong", || panic!()).is_err());
    assert_eq!(
        producer_executable(Some(&tool), &hash, || panic!()),
        Ok("/bound".into())
    );
    assert_eq!(
        producer_executable(None, &hash, || Err("missing".into())),
        Err("missing".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn fixed_source_reads_only_the_declared_tree_and_regular_blob() {
    use chrono_host_bootstrap::source::*;
    let id = "a".repeat(40);
    let oid = id.as_bytes();
    assert!(committed_reader::<(), _, _>(b"bad", oid, || panic!(), |_| panic!()).is_err());
    assert!(committed_reader(oid, oid, || Ok(7), |_| Ok(b"wrong\n".to_vec())).is_err());
    assert_eq!(
        committed_reader(oid, oid, || Ok(7), |_| Err("git".into())),
        Err("git".into())
    );
    assert_eq!(
        committed_reader(
            oid,
            oid,
            || Ok(7),
            |reader| {
                assert_eq!(*reader, 7);
                Ok(format!("{id}\n").into_bytes())
            }
        ),
        Ok(7)
    );
    assert!(tree_record(b"record").is_err());
    assert_eq!(tree_record(b"record\0"), Ok(b"record".as_slice()));
    for (mode, name) in [("120000", "file"), ("100644", "other")] {
        assert!(read_blob(&[mode, "blob", &id], name, "file", |_| panic!()).is_err());
    }
    assert_eq!(
        read_blob(&["100755", "blob", &id], "file", "file", |hash| {
            assert_eq!(hash, id);
            Err("read".into())
        }),
        Err("read".into())
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn root_identity_is_required_before_recording_a_source_commit() {
    use chrono_host_bootstrap::source::*;
    assert!(source_commit(None, |_| panic!()).is_err());
    let pair = Some(("root", "head"));
    assert_eq!(source_commit(pair, |_| Err("io".into())), Err("io".into()));
    assert!(source_commit(pair, |_| Ok(false)).is_err());
    assert_eq!(
        source_commit(pair, |path| Ok(path == "root")),
        Ok("head".into())
    );
    assert!(!dirty_status(String::new()));
    assert!(dirty_status(" ".into()));
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn original_header_source_and_registered_bytes_are_all_required() {
    use chrono_host_bootstrap::original::admit_original;
    assert_eq!(
        admit_original(false, false, false, false, false),
        Err("original producer header differs")
    );
    assert_eq!(
        admit_original(true, false, false, false, false),
        Err("original producer source is missing")
    );
    assert!(admit_original(true, true, false, true, true).is_err());
    assert!(admit_original(true, true, true, false, true).is_err());
    assert!(admit_original(true, true, true, true, false).is_err());
    assert_eq!(admit_original(true, true, true, true, true), Ok(()));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn fixed_stage_never_falls_back_to_live_inputs_when_identity_is_missing() {
    use chrono_host_bootstrap::owner::*;
    assert!(stage_origin(false, None, None).is_err());
    assert_eq!(stage_origin(true, None, None), Ok(None));
    let source = Some((Some("commit"), Some("tree")));
    assert_eq!(
        stage_origin(true, Some("commit"), source),
        Ok(Some(("commit", "tree")))
    );
    assert!(stage_origin(true, Some("commit"), None).is_err());
    assert!(stage_origin(true, Some("commit"), Some((None, Some("tree")))).is_err());
    assert!(stage_origin(true, Some("commit"), Some((Some("commit"), None))).is_err());
    assert_eq!(
        stage_origin(true, Some("other"), Some((Some("commit"), None))),
        Err("selected owner stage producer differs")
    );
    assert!(owner_revision(Some((None, Some("tree")))).is_err());
    assert_eq!(stage_digest(None, || panic!()), Ok(()));
    assert!(stage_digest(Some("a"), || "b".into()).is_err());
    let file = ("file", "hash", 7);
    assert!(retained_stage(file, file).is_ok());
    assert!(selected_owner(file, file).is_ok());
    for other in [
        ("changed", "hash", 7),
        ("file", "changed", 7),
        ("file", "hash", 8),
    ] {
        assert!(retained_stage(file, other).is_err());
        assert_eq!(
            selected_owner(file, other),
            Err("selected owner changed during construction")
        );
    }
    assert!(staged_copy(false, ("a", 2), ("a", 2)).is_err());
    assert!(staged_copy(true, ("a", 2), ("b", 2)).is_err());
    assert!(staged_copy(true, ("a", 2), ("a", 3)).is_err());
    assert!(staged_copy(true, ("a", 2), ("a", 2)).is_ok());
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn retained_slots_never_consume_an_unrelated_installation_report() {
    use chrono_host_bootstrap::owner::*;
    for (source, reference) in [
        (StageSource::Retained, "slot"),
        (StageSource::Slot, "stage"),
    ] {
        assert_eq!(
            select_stage(Ok(source), "stage", "slot", "install", || panic!()),
            Ok(("stage".into(), reference))
        );
    }
    assert_eq!(
        select_stage(Err("read".into()), "stage", "slot", "install", || panic!()),
        Err("read".into())
    );
    assert_eq!(
        select_stage(Ok(StageSource::Recover), "stage", "slot", "install", || Ok(
            "found".into()
        )),
        Ok(("found".into(), "install"))
    );
    for (host, passed, commit) in [
        (false, true, Some("a")),
        (true, false, Some("a")),
        (true, true, None),
        (true, true, Some("b")),
    ] {
        assert!(recover_from_report(host, passed, commit, "a", || panic!()).is_err());
    }
    assert_eq!(
        recover_from_report(true, true, Some("a"), "a", || Err("streams".into())),
        Err("streams".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn stage_streams_must_have_a_single_valid_directory() {
    use chrono_host_bootstrap::owner::{StageDirectory::*, *};
    let wanted = Some(("stage", "sha"));
    for source in [None, Some(("foreign", "sha")), Some(("stage", "other"))] {
        assert_eq!(
            recovery_streams(Missing, source, "stage", "sha", "o", "e", |_| panic!()),
            Ok(Missing)
        );
    }
    let trace = std::cell::RefCell::new(Vec::new());
    let found = recovery_streams(Missing, wanted, "stage", "sha", "o", "e", |path| {
        trace.borrow_mut().push(path);
        Ok("one")
    })
    .unwrap();
    assert_eq!(*trace.borrow(), ["o", "e"]);
    assert_eq!(recovery_directory(found), Ok("one/report.json".into()));
    let different = recovery_streams(Single("one"), wanted, "stage", "sha", "out", "err", |_| {
        Ok("two")
    })
    .unwrap();
    assert_eq!(different, Ambiguous);
    assert!(recovery_directory(different).is_err());
    let split = recovery_streams(Missing, wanted, "stage", "sha", "out", "err", Ok).unwrap();
    assert_eq!(split, Ambiguous);
    assert_eq!(
        recovery_streams(split, wanted, "stage", "sha", "o", "e", |path| Err(
            path.into()
        )),
        Err("o".into())
    );
    assert_eq!(
        recovery_streams(Single("one"), wanted, "stage", "sha", "o", "e", |path| {
            if path == "o" {
                Ok("one")
            } else {
                Err("stderr".into())
            }
        }),
        Err("stderr".into())
    );
    assert_eq!(
        recovery_path(None, false, || panic!()),
        Err("stage stream directory missing".into())
    );
    assert_eq!(
        recovery_path(Some("dir"), false, || panic!()),
        Err("invalid stage stream directory".into())
    );
    assert_eq!(
        recovery_path(Some("dir"), true, || Err("prefix".into())),
        Err("prefix".into())
    );
    assert_eq!(recovery_path(Some("dir"), true, || Ok(())), Ok("dir"));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn rotating_stage_recovery_and_qualification_recheck_all_observations() {
    use chrono_host_bootstrap::owner::*;
    assert!(recovered_report(0, None).is_err());
    assert!(recovered_report(2, Some("one")).is_err());
    assert_eq!(
        recovered_report(1, Some("one")),
        Ok("one/report.json".into())
    );
    assert!(adopted_slot("slot", "slot", None).is_ok());
    assert!(adopted_slot("other", "slot", None).is_err());
    assert!(adopted_slot("other", "slot", Some("slot")).is_ok());
    assert!(publication_record("x", "x", true, true).is_ok());
    assert!(publication_record("x", "y", true, true).is_err());
    assert!(publication_record("x", "x", false, true).is_err());
    assert!(publication_record("x", "x", true, false).is_err());
    assert!(selected_destination(Some("a"), "a", 2).is_err());
    assert!(selected_destination(None, "a", 1).is_err());
    assert!(selected_destination(Some("a"), "a", 1).is_ok());
    assert!(recheck_selected(b"a", b"b", || panic!()).is_err());
    assert!(recheck_selected(b"a", b"a", || Ok(false)).is_err());
    assert_eq!(
        recheck_selected(b"a", b"a", || Err("read".into())),
        Err("read".into())
    );
    assert!(recheck_selected(b"a", b"a", || Ok(true)).is_ok());
    assert_eq!(
        first_difference(&["a", "b", "c"], |key| match key {
            "a" => true,
            "b" => false,
            _ => panic!(),
        }),
        Some("b")
    );
    assert_eq!(first_difference(&["a", "b"], |_| true), None);
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn upgrade_keeps_the_first_failure_and_requires_current_adoption() {
    use chrono_host_bootstrap::lifecycle::*;
    assert!(upgrade_ready(None, false).is_err());
    assert!(upgrade_ready(Some(false), true).is_err());
    assert!(upgrade_ready(Some(false), false).is_ok());
    assert_eq!(
        upgrade_path(Err::<Option<u8>, _>(1), |_| panic!(), || panic!()),
        Err(1)
    );
    assert_eq!(upgrade_path(Ok(Some(2)), |n| Err(n), || panic!()), Err(2));
    assert_eq!(
        upgrade_path(Ok(None::<u8>), |_| panic!(), || Err(3)),
        Err(3)
    );
    assert_eq!(current_report(true, false, || panic!()), Ok::<_, u8>(false));
    assert_eq!(current_report(true, true, || Err(4)), Err(4));
    assert_eq!(
        owner_transaction(|| Err(1), || panic!(), |_: u8| panic!(), || panic!()),
        Err(1)
    );
    assert_eq!(
        owner_transaction(|| Ok(()), || Err(2), |_: u8| panic!(), || panic!()),
        Err(2)
    );
    assert_eq!(
        owner_transaction(|| Ok(()), || Ok(3), |stage| Err(stage), || panic!()),
        Err(3)
    );
    assert_eq!(
        owner_transaction(|| Ok(()), || Ok(3), |_| Ok(()), || Err(4)),
        Err(4)
    );
    let calls = std::cell::RefCell::new(Vec::new());
    owner_transaction(
        || {
            calls.borrow_mut().push(1);
            Ok(())
        },
        || {
            calls.borrow_mut().push(2);
            Ok(3)
        },
        |stage| {
            calls.borrow_mut().push(stage);
            Ok(())
        },
        || {
            calls.borrow_mut().push(4);
            Ok::<_, u8>(())
        },
    )
    .unwrap();
    assert_eq!(calls.into_inner(), [1, 2, 3, 4]);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn only_missing_log_configuration_allows_direct_execution() {
    use chrono_host_bootstrap::construction::dispatch_logging;
    assert_eq!(
        dispatch_logging(Err((true, "missing")), || 7, || panic!()),
        Ok(7)
    );
    assert_eq!(
        dispatch_logging(Err((false, "denied")), || panic!(), || panic!()),
        Err("denied")
    );
    assert_eq!(
        dispatch_logging(Ok(()), || panic!(), || Err("start")),
        Err("start")
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn diagnostic_delivery_precedes_exit_and_preserves_errors() {
    use chrono_host_bootstrap::construction::write_events;
    let dropped = write_events(
        (),
        9,
        Some("failure".into()),
        |_, _| Err("closed".into()),
        |_| panic!(),
        |_, _| panic!(),
    );
    assert_eq!(dropped, Err("closed".into()));
    let trace = std::cell::RefCell::new(vec![]);
    let failed = write_events(
        5,
        23,
        Some("build".into()),
        |writer, message| {
            assert_eq!(message, "build");
            trace.borrow_mut().push("diagnostic");
            Ok(writer + 1)
        },
        |message| {
            assert_eq!(message, "build");
            trace.borrow_mut().push("stderr");
        },
        |writer, status| {
            assert_eq!((writer, status), (6, 23));
            trace.borrow_mut().push("exit");
            Err("flush".into())
        },
    );
    assert_eq!(failed, Err("flush".into()));
    assert_eq!(*trace.borrow(), ["diagnostic", "stderr", "exit"]);
    assert_eq!(
        write_events(
            (),
            0,
            None,
            |_, _| panic!(),
            |_| panic!(),
            |_, code| {
                assert_eq!(code, 0);
                Ok(())
            }
        ),
        Ok(0)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn existing_owner_and_diagnostics_preserve_failure_status() {
    use chrono_host_bootstrap::{construction::BuildFailure, lifecycle::*};
    assert_eq!(
        gate_marker(Some(false), false, false, || panic!(), || 1),
        Err(1)
    );
    assert_eq!(
        gate_marker(Some(true), false, true, || Err(2), || panic!()),
        Err(2)
    );
    assert_eq!(
        gate_marker(Some(true), false, false, || panic!(), || 1),
        Ok(false)
    );
    assert_eq!(gate_marker(None, true, true, || panic!(), || 1), Ok(true));
    assert!(!launch_owner(true, || true, || false, true, || panic!()).unwrap());
    assert!(launch_owner(false, || panic!(), || panic!(), true, || panic!()).unwrap());
    let fail = || BuildFailure {
        message: "first".into(),
        exit_code: Some(52),
    };
    assert_eq!(
        launch_owner(true, || false, || panic!(), true, || Err(fail()))
            .unwrap_err()
            .exit_code,
        Some(52)
    );
    assert_eq!(
        wrapper_outcome(Err::<(), _>(fail()), false, Some(1), || panic!())
            .unwrap_err()
            .exit_code,
        Some(52)
    );
    assert_eq!(
        wrapper_outcome(Ok(()), false, Some(2), || "wrapper".into())
            .unwrap_err()
            .exit_code,
        Some(2)
    );
    finish_attempt(Ok(()), Ok(()), || panic!()).unwrap();
    assert_eq!(
        finish_attempt(Err(fail()), Ok(()), || None)
            .unwrap_err()
            .message,
        "first"
    );
    let both = finish_attempt(Err(fail()), Err("finish".into()), || {
        Some("diagnostic".into())
    })
    .unwrap_err();
    assert_eq!(both.message, "first; owner attempt retention: finish");
    assert_eq!(both.exit_code, Some(52));
    assert_eq!(
        finish_attempt(Err(fail()), Ok(()), || Some("diagnostic".into()))
            .unwrap_err()
            .message,
        "first; owner attempt retention: diagnostic"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn deployment_needs_adoption_and_preserves_query_errors() {
    use chrono_host_bootstrap::lifecycle::*;
    assert!(current_adoption(Ok(Some(1))).is_ok());
    assert!(current_adoption(Ok(None::<u8>)).is_err());
    assert_eq!(
        current_adoption::<u8>(Err("query".into())),
        Err("query".into())
    );
    assert_eq!(
        lifecycle_status(false, false, || "not used".into()),
        Err("not used".into())
    );
    assert!(lifecycle_status(false, true, || panic!()).is_ok());
    assert!(lifecycle_status(true, false, || panic!()).is_ok());
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn transfer_relocates_only_the_producer_and_preserves_tool_metadata() {
    use chrono_host_bootstrap::shared::*;
    let sdk = |path: &str, hash: &str| {
        vec![policy::Executable {
            path: path.into(),
            sha256: hash.into(),
            version: "v".into(),
        }]
    };
    assert!(same_sdk(&sdk("new", "a"), &sdk("old", "a"), true));
    assert!(!same_sdk(&sdk("new", "a"), &sdk("old", "a"), false));
    assert!(!same_sdk(&sdk("new", "b"), &sdk("old", "a"), true));
    assert!(!same_sdk(&sdk("new", "a"), &vec![], true));
    assert!(startup_tool(true, "a", "a", 1, 1, 0o755));
    assert!(!startup_tool(false, "a", "a", 1, 1, 0o755));
    assert!(!startup_tool(true, "a", "a", 1, 2, 0o755));
    assert!(!startup_tool(true, "a", "a", 1, 1, 0o1000));
    assert_eq!(
        installed_tool("a", "b", 1, 1, || panic!(), 7),
        Ok::<_, u8>(false)
    );
    assert_eq!(installed_tool("a", "a", 1, 1, || Err(3), 7), Err(3));
    assert_eq!(
        installed_tool("a", "a", 1, 1, || Ok(5), 7),
        Ok::<_, u8>(false)
    );
    let paths = vec!["a".to_string(), "b".to_string()];
    let reversed = vec!["b".to_string(), "a".to_string()];
    assert!(installation_lists(&paths, &paths, &paths, &paths, &paths).is_ok());
    assert!(installation_lists(&paths, &paths, &reversed, &paths, &paths).is_err());
    assert!(installation_lists(&paths, &paths, &paths, &paths, &reversed).is_err());
    assert!(registration_ready("chrono-host-startup/v1", 1, 0).is_err());
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn installed_evidence_stops_at_first_mismatch() {
    use chrono_host_bootstrap::{
        construction::{BuildFailure, ConstructionSteps},
        shared::verify_installation,
    };
    use std::cell::RefCell;

    struct Rows<'a>(&'a RefCell<Vec<usize>>, usize, usize);
    impl ConstructionSteps<BuildFailure> for Rows<'_> {
        fn run(&mut self, index: usize) -> Result<(), BuildFailure> {
            let step = self.1 + index;
            self.0.borrow_mut().push(step);
            if step == self.2 {
                return Err(BuildFailure {
                    exit_code: Some(42),
                    message: "bad row".into(),
                });
            }
            Ok(())
        }
    }

    for stop in 0..=7 {
        let trace = RefCell::new(vec![]);
        let result = verify_installation(
            stop != 0,
            2,
            &mut Rows(&trace, 1, stop),
            || {
                trace.borrow_mut().push(3);
                Ok((vec![7], vec![if stop == 3 { 8 } else { 7 }]))
            },
            2,
            &mut Rows(&trace, 4, stop),
            || {
                trace.borrow_mut().push(6);
                if stop == 6 {
                    return Err(BuildFailure {
                        exit_code: Some(23),
                        message: "sdk".into(),
                    });
                }
                Ok(())
            },
        );
        assert_eq!(*trace.borrow(), (1..=stop.min(6)).collect::<Vec<_>>());
        match stop {
            0 => assert_eq!(
                result.unwrap_err().message,
                "startup installation source differs"
            ),
            3 => assert_eq!(
                result.unwrap_err().message,
                "installed startup report differs"
            ),
            6 => assert_eq!(result.unwrap_err().exit_code, Some(23)),
            7 => result.unwrap(),
            _ => assert_eq!(result.unwrap_err().exit_code, Some(42)),
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn verify_checks_exact_versions_payloads_and_installed_paths() {
    use chrono_host_bootstrap::shared::*;
    let local = || {
        vec![policy::Executable {
            path: "/local".into(),
            sha256: "sha".into(),
            version: "v".into(),
        }]
    };
    let versions = (Some("c"), Some("r"));
    for (count, observed) in [
        (3, versions),
        (2, (None, Some("r"))),
        (2, (Some("c"), Some("x"))),
    ] {
        let err = consumer_sdk(count, "c", "r", observed, Some(local()), || panic!()).unwrap_err();
        assert_eq!(err, "startup consumer toolchain differs");
    }
    assert!(consumer_sdk(2, "c", "r", versions, None, || panic!()).is_err());
    let err = consumer_sdk(
        2,
        "c",
        "r",
        versions,
        Some(local()),
        || Err("decode".into()),
    );
    assert_eq!(err.unwrap_err(), "decode");
    let mut relocated = local();
    relocated[0].path = "/producer".into();
    let sdk = consumer_sdk(2, "c", "r", versions, Some(local()), || Ok(relocated)).unwrap();
    assert!(installed_sdk(&sdk, None).is_err());
    assert!(installed_sdk(&sdk, Some(&local())).is_ok());
    let mut moved = local();
    moved[0].path = "/moved".into();
    assert!(installed_sdk(&sdk, Some(&moved)).is_err());
    moved[0].sha256 = "wrong".into();
    assert!(consumer_sdk(2, "c", "r", versions, Some(local()), || Ok(moved)).is_err());
    assert!(installed_stream("a", "a", 7, 7).is_ok());
    assert!(installed_stream("a", "a", 7, 8).is_err());
    assert!(installed_stream("a", "b", 7, 7).is_err());
    assert!(require_tool(Ok(true), || panic!()).is_ok());
    assert_eq!(
        require_tool(Err("stat".into()), || panic!()),
        Err("stat".into())
    );
    assert_eq!(
        require_tool(Ok(false), || "mode".into()),
        Err("mode".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn startup_receipts_follow_the_complete_ordered_transfer() {
    use chrono_host_bootstrap::{construction::ConstructionSteps, shared::*};
    struct Writes(Vec<usize>);
    impl ConstructionSteps<String> for Writes {
        fn run(&mut self, index: usize) -> Result<(), String> {
            self.0.push(index);
            if index == 1 {
                Err("replace".into())
            } else {
                Ok(())
            }
        }
    }
    let mut steps = Writes(vec![]);
    assert!(install_writes(false, 3, &mut steps, || panic!()).is_err());
    assert!(steps.0.is_empty());
    assert_eq!(
        install_writes(true, 3, &mut steps, || panic!()),
        Err("replace".into())
    );
    assert_eq!(steps.0, [0, 1]);
    assert_eq!(
        install_writes(true, 1, &mut steps, || Err("receipt".into())),
        Err("receipt".into())
    );
    assert_eq!(
        publish_export(false, || 1, || panic!(), || panic!(), || panic!()),
        Err(1)
    );
    assert_eq!(
        publish_export(true, || 1, || Err(2), || panic!(), || panic!()),
        Err(2)
    );
    assert_eq!(
        publish_export(true, || 1, || Ok(()), || Err(3), || panic!()),
        Err(3)
    );
    assert_eq!(
        publish_export(true, || 1, || Ok(()), || Ok(()), || Err(4)),
        Err(4)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn startup_rejects_foreign_manifests_and_missing_producer_exit() {
    use chrono_host_bootstrap::shared::*;
    let schema = "chrono-host-startup-artifact/v1";
    let profiles = vec!["build".into()];
    assert!(
        manifest_admission(schema, "a", "a", "b", "b", true, true, &profiles, &profiles).is_ok()
    );
    for (source, platform) in [(false, true), (true, false)] {
        assert!(
            manifest_admission(
                schema, "a", "a", "b", "b", source, platform, &profiles, &profiles
            )
            .is_err()
        );
    }
    assert!(
        installed_profile(
            "chrono-host-startup-install/v1",
            &profiles,
            &profiles,
            &vec!["other".into()]
        )
        .is_err()
    );
    assert!(producer_outcome(Some(0), || panic!()).is_ok());
    for code in [None, Some(9)] {
        let error = producer_outcome(code, || "producer".into()).unwrap_err();
        assert_eq!(error.exit_code, code);
        assert_eq!(error.message, "producer");
    }
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn cargo_records_keep_the_exact_pending_proof_and_invocation() {
    use chrono_host_bootstrap::cargo_proofs::*;
    assert!(dependency_summary(true, b"123"));
    assert!(!dependency_summary(true, b""));
    assert!(!dependency_summary(true, b"1a"));
    assert!(!dependency_summary(false, b"2"));
    let mut pending = Some("root");
    assert_eq!(bind_pending(&mut pending, true, false), Err(false));
    assert_eq!(bind_pending(&mut pending, false, true), Ok(None));
    assert_eq!(bind_pending(&mut pending, true, true), Ok(Some("root")));
    assert_eq!(bind_pending(&mut pending, true, true), Err(true));
    assert!(proof_target(&vec!["lib".into()], &vec!["bin".into()]).is_err());
    assert_eq!(
        proof_target(&vec!["example".into()], &vec!["lib".into()]),
        Ok(true)
    );
    assert_eq!(proof_target(&vec!["bin".into()], &vec![]), Ok(false));
    assert!(checked_parent(false).is_err());
    assert!(archive_invocation(true, false, true, Some("a"), "a").is_ok());
    assert!(archive_invocation(true, true, true, Some("a"), "a").is_err());
    assert!(archive_invocation(true, false, true, None, "a").is_err());
    assert!(archive_invocation(true, false, true, Some("b"), "a").is_err());
    assert_eq!(
        collected_output(false, "proof", || panic!()),
        Ok("proof".into())
    );
    assert_eq!(
        collected_output(true, "proof", || Err("encode".into())),
        Err("encode".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn cargo_collection_failures_stop_before_later_identity_reads() {
    use chrono_host_bootstrap::cargo_proofs::*;
    assert!(proof_process(true, false, true, true, || panic!(), || panic!()).is_err());
    assert_eq!(
        proof_process(true, true, true, true, || Err("stream".into()), || panic!()),
        Err("stream".into())
    );
    assert!(proof_process(true, true, true, true, || Ok(false), || panic!()).is_err());
    assert!(proof_process(true, true, true, true, || Ok(true), || Ok(false)).is_err());
    assert!(archive_artifact(true, true, true, true, 0).is_err());
    assert!(archive_artifact(true, true, false, true, 4).is_err());
    assert!(archive_artifact(true, true, true, true, 4).is_ok());
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn recovery_retries_only_a_rejected_fresh_library_once_and_keeps_original_errors() {
    use chrono_host_bootstrap::proved_build::*;
    assert_eq!(retry_allowed(false, true, "new".into()), Err("new".into()));
    assert_eq!(
        retry_allowed(true, false, "used".into()),
        Err("used".into())
    );
    assert_eq!(
        retry_allowed(true, true, "cache".into()),
        Ok("cache".into())
    );
    assert_eq!(retry_once(17, |_| panic!(), |code| code), Err(17));
    assert_eq!(
        retry_once(
            0,
            |allowed| {
                assert!(!allowed);
                Err(4)
            },
            |_| panic!()
        ),
        Err(4)
    );
    assert_eq!(
        retained_result(Err(("build".into(), Some(3))), Err("disk".into()), "dir"),
        Err((
            "build; original retention failed: disk; preserve dir".into(),
            Some(3)
        ))
    );
    assert_eq!(
        retained_result(Ok(()), Err("disk".into()), "dir"),
        Err(("disk".into(), None))
    );
    assert_eq!(
        retained_result(Err(("build".into(), Some(5))), Ok(()), "dir"),
        Err(("build; original: dir".into(), Some(5)))
    );
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn final_binary_needs_a_bound_matching_compiler_output() {
    use chrono_host_bootstrap::proved_build::*;
    assert_eq!(count_output(4095), Ok(4096));
    assert!(count_output(4096).is_err());
    assert!(count_output(usize::MAX).is_err());
    assert_eq!(bind_output(false, false, || panic!()), Ok::<_, u8>(false));
    assert_eq!(bind_output(true, false, || panic!()), Ok::<_, u8>(true));
    assert_eq!(bind_output(true, true, || Err(3)), Err(3));
    assert_eq!(bind_output(false, true, || Ok(())), Ok::<_, u8>(true));
    assert!(final_original(false).is_err());
    assert!(final_original(true).is_ok());
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn batch_rejects_cycles_and_never_publishes_links_after_an_install_error() {
    use policy::ci_batch::*;
    assert_eq!(expand_link(false, 1, 2), None);
    assert_eq!(expand_link(true, 1, 2), Some((1, 2)));
    let mut line = b"keep:".to_vec();
    assert!(!refresh_asset(
        &mut line,
        b"asset?old",
        b"prefix",
        Some(b"tag/a?old"),
        b"x"
    ));
    assert_eq!(&line, b"keep:prefix");
    assert!(refresh_asset(
        &mut line,
        b"asset",
        b"prefix",
        Some(b"tag/a"),
        b"x"
    ));
    assert_eq!(&line, b"keep:prefixasset?request=x");
    assert_eq!(
        tool_target(Some("fixed"), || panic!()),
        Ok::<_, u8>("fixed")
    );
    assert_eq!(install_batch(true, || Err::<u8, _>(3), || panic!()), Err(3));
    assert_eq!(install_batch(true, || Ok(1), || Err(4)), Err(4));
    assert_eq!(
        install_batch(false, || panic!(), || Ok(())),
        Ok::<Option<u8>, u8>(None)
    );
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn missing_program_diagnostics_keep_the_original_shell_status() {
    use policy::component_check::*;
    for legacy in [true, false] {
        assert_eq!(
            command_diagnostic(
                legacy,
                true,
                true,
                |code| assert_eq!(code, 127),
                |_| panic!()
            ),
            127
        );
    }
    for (legacy, missing, expected) in [
        (true, true, 1),
        (true, false, 1),
        (false, true, 127),
        (false, false, 126),
    ] {
        assert_eq!(
            command_diagnostic(
                legacy,
                missing,
                false,
                |_| panic!(),
                |code| assert_eq!(code, expected)
            ),
            expected
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_rejects_missing_binary_and_only_reports_failed_proofs() {
    use policy::component_check::*;
    for (selected, executable, message) in [
        (false, true, "native release entry was not identified"),
        (true, false, "native release executable is missing"),
    ] {
        assert_eq!(
            export_binary(
                selected,
                executable,
                || panic!(),
                |msg| assert_eq!(msg, message)
            ),
            1
        );
    }
    let called = std::cell::Cell::new(false);
    assert_eq!(
        export_binary(true, true, || called.set(true), |_| panic!()),
        0
    );
    assert!(called.get());
    assert_eq!(report_proof(0, Some("failure"), |_| panic!()), 0);
    assert_eq!(report_proof(19, None, |_| panic!()), 19);
    let log = std::cell::Cell::new("");
    assert_eq!(report_proof(19, Some("failure"), |m| log.set(m)), 1);
    assert_eq!(log.get(), "failure");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn native_cargo_output_needs_one_matching_metadata_path() {
    use chrono_host_bootstrap::{
        cargo_proofs::{Layout, output_directories},
        verified_cargo::{NativeRow, NativeTarget, native_library_stem},
    };
    let row = |files| NativeRow {
        reason: "compiler-artifact".into(),
        manifest_path: Some("manifest".into()),
        target: Some(NativeTarget {
            kind: vec!["lib".into()],
        }),
        filenames: files,
    };
    let valid = || row(Some(vec!["out/libtool.rmeta".into()]));
    assert_eq!(
        native_library_stem(&vec![valid()], "manifest").unwrap(),
        b"out/tool"
    );
    assert_eq!(
        native_library_stem(&vec![valid()], "other").unwrap_err(),
        "no native Cargo metadata artifact matched"
    );
    assert_eq!(
        native_library_stem(&vec![valid(), row(None)], "manifest").unwrap_err(),
        "matched native Cargo artifact has no filenames"
    );
    assert_eq!(
        native_library_stem(&vec![valid(), valid()], "manifest").unwrap_err(),
        "multiple native Cargo metadata artifacts matched"
    );
    assert_eq!(output_directories(Layout::Library), ("deps", None));
    assert_eq!(
        output_directories(Layout::Example),
        ("examples", Some("examples"))
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn owner_inventory_and_stage_protection_preserve_failures() {
    use chrono_host_bootstrap::{lifecycle::recheck_owner, owner::*};
    assert_eq!(
        inventory_record(b"worktree /primary\0worktree /other"),
        b"worktree /primary"
    );
    assert_eq!(inventory_record(b"\0worktree /later"), b"");
    assert_eq!(inventory_record(b"worktree /raw\xff"), b"worktree /raw\xff");
    assert_eq!(adoption_search(None), Ok(None));
    assert_eq!(adoption_search(Some(None)), Err("non UTF-8 PATH"));
    assert_eq!(adoption_search(Some(Some("/bin"))), Ok(Some("/bin")));
    assert_eq!(current_target::<u8, u8, _>(false, || panic!()), Ok(None));
    assert_eq!(current_target::<u8, _, _>(true, || Err(2)), Err(2));
    assert_eq!(current_target::<_, u8, _>(true, || Ok(4)), Ok(Some(4)));
    assert_eq!(
        protect_stage::<u8, _, _>(false, || panic!(), || panic!()),
        Ok(())
    );
    assert_eq!(protect_stage(true, || Err(3), || panic!()), Err(3));
    let calls = std::cell::RefCell::new(Vec::new());
    assert_eq!(
        protect_stage(
            true,
            || {
                calls.borrow_mut().push(1);
                Ok(())
            },
            || {
                calls.borrow_mut().push(2);
                Err(4)
            }
        ),
        Err(4)
    );
    assert_eq!(*calls.borrow(), [1, 2]);
    assert!(recheck_owner(false, || panic!()).is_err());
    assert_eq!(
        recheck_owner(true, || Err("read".into())),
        Err("read".into())
    );
    assert!(recheck_owner(true, || Ok(false)).is_err());
    assert!(recheck_owner(true, || Ok(true)).is_ok());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn owner_selection_never_falls_back_after_a_read_error() {
    use chrono_host_bootstrap::lifecycle::*;
    assert_eq!(
        owner_program(false, 1, Err((false, 5)), || panic!()),
        Err(5)
    );
    assert_eq!(owner_program(false, 1, Err((true, 5)), || Ok(2)), Ok(2));
    assert_eq!(owner_program(true, 1, Err((true, 5)), || panic!()), Ok(1));
    assert_eq!(
        owner_program(false, 1, Ok::<_, (bool, u8)>(()), || panic!()),
        Ok(1)
    );
    assert!(!owner_participation(Ok(false), || panic!()).unwrap());
    assert!(owner_participation(Ok(true), || Ok(true)).unwrap());
    assert_eq!(
        owner_participation(Err("refused".into()), || panic!())
            .unwrap_err()
            .message,
        "refused"
    );
    assert!(decode_retained::<(), _>(Some("unknown"), || panic!()).is_err());
    assert_eq!(
        decode_retained(Some("chrono-retained-process/v1"), || Ok(8)),
        Ok(8)
    );
    assert_eq!(
        decode_retained::<(), _>(Some("chrono-retained-process/v2"), || Err("wire".into())),
        Err("wire".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn owner_report_preserves_write_and_child_failures() {
    use chrono_host_bootstrap::lifecycle::*;
    for exit in [None, Some(0), Some(19)] {
        let failure =
            phase_report::<(), _, _, _>(Err("json"), exit, || Ok(()), String::from).unwrap_err();
        assert_eq!(failure.exit_code, exit.filter(|v| *v != 0));
        assert_eq!(failure.message, "json");
    }
    let failure =
        phase_report::<(), _, _, _>(Err("json"), Some(19), || Err("write".into()), |_| panic!())
            .unwrap_err();
    assert_eq!(failure.message, "write");
    assert_eq!(failure.exit_code, None);
    assert_eq!(
        phase_report(Ok::<_, u8>(5), None, || panic!(), |_| panic!()).unwrap(),
        5
    );
    assert!(record_consumer(false, Some(3), || panic!(), |_| panic!()).is_err());
    assert_eq!(
        record_consumer(true, Some(3), || Err("write".into()), |_| panic!()),
        Err("write".into())
    );
    assert_eq!(
        record_consumer(true, None::<u8>, || Ok(()), |_| panic!()),
        Ok(())
    );
    assert_eq!(
        record_consumer(true, Some(3), || Ok(()), |n| Err(n.to_string())),
        Err("3".into())
    );
    managed_result(None::<u8>, |_| panic!()).unwrap();
    assert_eq!(
        managed_result(Some("child"), |m| Err(m.into()))
            .unwrap_err()
            .message,
        "child"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn cargo_paths_and_packages_preserve_order_and_reject_unbound_outputs() {
    use chrono_host_bootstrap::{cargo_proofs::*, proved_build::*};
    let mut args = vec!["build".into()];
    append_packages(&mut args, &["a".into(), "b".into()]);
    assert_eq!(args, ["build", "--package", "a", "--package", "b"]);
    assert_eq!(
        path_component(true, false, 7, |_| (2, false), |_| panic!()),
        Err("compiler source path escapes its root")
    );
    assert_eq!(
        path_component(true, false, 7, |_| (2, true), |_| panic!()),
        Ok(2)
    );
    assert_eq!(
        path_component(false, true, 7, |_| panic!(), |_| panic!()),
        Ok(7)
    );
    assert_eq!(
        path_component(false, false, 7, |_| panic!(), |n| n + 1),
        Ok(8)
    );
    assert_eq!(preserve_original(Err((true, 1)), || panic!()), Ok(()));
    assert_eq!(preserve_original(Err((false, 1)), || panic!()), Err(1));
    assert_eq!(preserve_original(Ok(()), || Err(7)), Err(7));
    assert!(required_library(None::<u8>).is_err());
    assert_eq!(required_library(Some(9)), Ok(9));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn owner_binding_rejects_changes_during_hashing() {
    use chrono_host_bootstrap::owner::bind_observation;
    let first = (12, 10, 3);
    let observe =
        |path, stamp, len| bind_observation("id".into(), path, first, stamp, "sha".into(), len);
    assert_eq!(
        observe("id", first, 12),
        Ok(("id".into(), "sha".into(), 12))
    );
    for (path, stamp, len) in [
        ("new", first, 12),
        ("id", (12, 10, 4), 12),
        ("id", (13, 10, 3), 13),
        ("id", first, 11),
    ] {
        assert_eq!(
            observe(path, stamp, len),
            Err("owner executable changed during observation")
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn component_dispatch_keeps_pipeline_errors_and_pending_signals() {
    use policy::component_check::*;
    assert_eq!(
        dispatch_mode(Mode::Usage, false, true, false, 1, true),
        Err(true)
    );
    assert_eq!(
        dispatch_mode(Mode::Native, true, false, false, 1, false),
        Err(false)
    );
    assert_eq!(
        dispatch_mode(Mode::Native, false, true, true, 1, true),
        Ok(Mode::Native)
    );
    assert_eq!(consumer_check(3, 2, true, || panic!(), || panic!()), 2);
    assert_eq!(consumer_check(3, 0, false, || panic!(), || panic!()), 3);
    assert_eq!(consumer_check(0, 0, true, || 5, || panic!()), 5);
    assert_eq!(consumer_check(0, 0, false, || panic!(), || 7), 7);
    assert_eq!(
        cleanup_guard(
            7,
            15,
            |guard, code| {
                assert_eq!(guard, 7);
                code
            },
            |_| panic!()
        ),
        143
    );
    assert_eq!(cleanup_guard(7, 0, |_, _| panic!(), |guard| guard), 7);
    let mut slot = Some(2);
    assert_eq!(protect_directory(&mut slot, Err(4), |code| code), 4);
    assert_eq!(slot, Some(2));
    assert_eq!(protect_directory(&mut slot, Ok(5), |_: u8| panic!()), 0);
    assert_eq!(slot, Some(5));
    let mut text = vec![];
    assert_eq!(render_token(&mut text, b"%1$s", b"%s", b"12"), 4);
    assert_eq!(render_token(&mut text, b"%2$d", b"n", b"12"), 4);
    assert_eq!(render_token(&mut text, b"%%", b"n", b"12"), 2);
    assert_eq!(render_token(&mut text, b"%x", b"n", b"12"), 1);
    assert_eq!(&text, b"%s12%%");
}
