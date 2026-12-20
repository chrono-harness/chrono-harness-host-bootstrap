#[cfg(verus_keep_ghost)]
use super::policy::execution::operation_argument;

use super::expect;
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::execution::operation_argument;
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
#[test]
fn a_digest_mismatch_never_invokes_the_version_probe() {
    use chrono_host_bootstrap::bindings::probe_bound_tool;
    let skipped: Option<()> =
        probe_bound_tool("other", "pinned", || panic!("unbound version query"));
    assert_eq!(skipped, None);
    assert_eq!(
        probe_bound_tool("pinned", "pinned", || Ok::<_, ()>("v")),
        Some(Ok("v"))
    );
    assert_eq!(
        probe_bound_tool("pinned", "pinned", || Err::<(), _>("launch")),
        Some(Err("launch"))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn stream_failures_preserve_first_error_and_argument_order() {
    use chrono_host_bootstrap::execution::{bound_arguments, joined_operation};
    let declared = [
        "a",
        "{operation-output}",
        "x{operation-output}",
        "{operation-output}",
    ]
    .map(String::from);
    let actual = bound_arguments("tool".to_owned(), &declared, "run/2.output");
    assert_eq!(
        actual,
        [
            "tool",
            "a",
            "run/2.output",
            "x{operation-output}",
            "run/2.output"
        ]
    );
    for (wait, stdout, stderr, expected) in [
        (Err("wait"), Err("out"), Err("err"), Err("wait")),
        (Ok(1), Err("out"), Err("err"), Err("out")),
        (Ok(2), Ok(3), Err("err"), Err("err")),
        (Ok(9), Ok(3), Ok(4), Ok((9, 3, 4))),
    ] {
        assert_eq!(joined_operation(wait, stdout, stderr), expected);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn original_sdk_requires_exact_shape_and_selected_compiler() {
    use chrono_host_bootstrap::original::sdk_record;
    let valid = |versions, fields, toolchain, cargo, rustc, compiler| {
        sdk_record(
            versions, fields, toolchain, cargo, rustc, compiler, "stable", "/cargo", "/rustc",
        )
    };
    let tc = Some("stable");
    let cargo = Some("/cargo");
    let rustc = Some("/rustc");
    assert!(valid(true, 4, tc, cargo, rustc, rustc));
    assert!(!valid(false, 4, tc, cargo, rustc, rustc));
    assert!(!valid(true, 5, tc, cargo, rustc, rustc));
    assert!(!valid(true, 4, Some("other"), cargo, rustc, rustc));
    assert!(!valid(true, 4, tc, None, rustc, rustc));
    assert!(!valid(true, 4, tc, cargo, cargo, rustc));
    assert!(!valid(true, 4, tc, cargo, rustc, cargo));
    assert!(!valid(true, 4, tc, cargo, rustc, None));
}

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn only_the_declared_argument_uses_the_current_attempt_output() {
    let output = ".chrono-harness/state/bootstrap-current/0.output";
    let bound = operation_argument("{operation-output}", output);
    let literal = operation_argument("verus-download.headers", output);
    proof {
        reveal_strlit("{operation-output}");
        reveal_strlit("verus-download.headers");
        assert("{operation-output}"@.len() != "verus-download.headers"@.len());
    }
    expect(super::policy::artifact_identity::equal_text(bound, output));
    expect(super::policy::artifact_identity::equal_text(literal, "verus-download.headers"));
}
}
