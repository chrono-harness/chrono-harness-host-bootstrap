#[cfg(verus_keep_ghost)]
use super::policy::construction::{complete_outcome, published_slot};

use super::expect;
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::construction::{complete_outcome, published_slot};
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
#[test]
fn operation_failure_retains_the_exit_and_original_record() {
    use chrono_host_bootstrap::{
        construction::{BuildFailure, record_operation},
        execution::{Operation, Stream},
    };
    let stream = |name: &str| Stream {
        path: name.into(),
        sha256: "digest".into(),
        size: 2,
    };
    let record = |exit_code| Operation {
        operation: "build".into(),
        tool: "rustc".into(),
        argv: vec!["/rustc".into(), "input".into()],
        cwd: "/root".into(),
        executable_sha256: "exe".into(),
        pid: 42,
        exit_code,
        stdout: stream("out"),
        stderr: stream("err"),
        duration_seconds: 0.5,
        reused_from: None,
    };
    let mut records = vec![];
    record_operation(&mut records, record(0), |_| panic!("successful operation")).unwrap();
    let failure =
        record_operation(&mut records, record(101), |row| row.argv[1].clone()).unwrap_err();
    assert_eq!(failure.exit_code, Some(101));
    assert_eq!(failure.message, "input");
    assert_eq!(records.len(), 2);
    assert_eq!(records[0].exit_code, 0);
    assert_eq!(records[1].exit_code, 101);
    assert_eq!(records[1].stderr.path, "err");
    let selection = BuildFailure::from("selection failed");
    assert_eq!(selection.message, "selection failed");
    assert_eq!(selection.exit_code, None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sdk_selection_only_consumes_preparation_after_complete_success() {
    use chrono_host_bootstrap::construction::take_prepared;
    let mut prepared = Some("sdk");
    let expected = vec!["first".into(), "last".into()];
    let reversed = vec!["last".into(), "first".into()];
    let ok = vec![0, 0];
    for (names, codes) in [
        (&reversed, &ok),
        (&expected, &vec![0]),
        (&expected, &vec![0, 101]),
    ] {
        assert_eq!(
            take_prepared(&expected, names, codes, &mut prepared),
            Err("bootstrap prerequisites have not succeeded")
        );
        assert_eq!(prepared, Some("sdk"));
    }
    assert_eq!(
        take_prepared(&expected, &expected, &ok, &mut prepared),
        Ok("sdk")
    );
    assert_eq!(prepared, None);
    assert_eq!(
        take_prepared(&expected, &expected, &ok, &mut prepared),
        Err("bootstrap SDK selection already attempted")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn adopted_source_is_reserved_for_the_participation_program() {
    use chrono_host_bootstrap::construction::install_source;
    for (destination, adopted, expected) in [
        ("owner", Some("prior"), ("prior", true)),
        ("owner", None, ("built", true)),
        ("other", Some("prior"), ("built", false)),
        ("other", None, ("built", false)),
    ] {
        assert_eq!(
            install_source(destination, "owner", "built", adopted),
            expected
        );
    }
}

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn only_a_successful_run_with_a_declared_slot_publishes_a_current_report() {
    let current = published_slot(Some("core"), true);
    let failed = published_slot(Some("core"), false);
    let run_only = published_slot(None, true);
    let failed_run_only = published_slot(None, false);
    expect(current.is_some() && super::policy::artifact_identity::equal_text(current.unwrap(), "core"));
    expect(failed.is_none() && run_only.is_none() && failed_run_only.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn build_outcome_preserves_the_first_failure_and_rejects_incomplete_success() {
    let original_complete = complete_outcome(Err(37u32), true);
    let original_incomplete = complete_outcome(Err(42u32), false);
    let incomplete = complete_outcome::<u32>(Ok(()), false);
    let complete = complete_outcome::<u32>(Ok(()), true);
    expect(matches!(original_complete, Err(Some(37))));
    expect(matches!(original_incomplete, Err(Some(42))));
    expect(matches!(incomplete, Err(None)));
    expect(matches!(complete, Ok(())));
}
}
