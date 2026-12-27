#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
verus! {
fn invalid_offer_keeps_the_original_error(error: String) {
    let stream = |_:u8| -> (r: Result<(),String>) requires false, { Ok(()) };
    let bulk = |_:u8, _:u8| -> (r: Result<(),String>) requires false, { Ok(()) };
    let out = super::policy::report_query::delivery(Err(error), 2, stream, bulk);
    assert(out == Err::<(),String>(error));
}
}

#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::{bindings::Environment, report_query};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
fn query(input: Value) -> Result<Value, String> {
    let bytes = serde_json::to_vec(&input).unwrap();
    report_query::read(Path::new("."), &Environment::new(), bytes.as_slice())
}

#[test]
fn negotiated_reports_read_the_original_json_before_answering() {
    use chrono_bulk::{ENV, Exchange, Receiver};
    let mut query = br#"{"operation":"platform"}"#.to_vec();
    query.resize(400, b' ');
    let mut plain = Vec::new();
    let read = |input: &mut dyn std::io::Read| {
        report_query::read(Path::new("."), &Environment::new(), input)
    };
    report_query::serve(Ok(None), &query[..], &mut plain, read).unwrap();
    let platform: Value = serde_json::from_slice(&plain).unwrap();
    assert!(platform["machine"].is_string() && platform["system"].is_string());
    let operation = "original-report-v1";
    let exchange = Exchange::new(operation, &query, 80, 80, 1024, 1024).unwrap();
    let mut env = std::collections::BTreeMap::new();
    exchange.configure(&mut env);
    let offer = || Receiver::parse(operation, &env[ENV], 1024, 1024).map(Some);
    let mut stdout = Vec::new();
    let mut bad = exchange.input(&query).to_vec();
    bad.pop();
    assert!(
        report_query::serve(
            offer(),
            &bad[..],
            &mut stdout,
            |_| -> Result<Value, String> { panic!("invalid input reached business logic") }
        )
        .is_err()
    );
    assert!(stdout.is_empty());
    assert!(
        report_query::serve(Err("invalid offer".into()), &query[..], &mut stdout, read).is_err()
    );
    assert!(stdout.is_empty());
    report_query::serve(offer(), exchange.input(&query), &mut stdout, read).unwrap();
    assert_eq!(exchange.finish(stdout).unwrap(), plain);
}

#[test]
fn archive_queries_preserve_both_directions_and_reject_failed_validation() {
    use chrono_bulk::{ENV, Exchange, Receiver};
    let operation = "validate-cargo-proof-originals";
    let original = json!({"report":"Ω".repeat(300)});
    let bytes = serde_json::to_vec(&original).unwrap();
    for pipe_in in [80, 1024] {
        for pipe_out in [80, 1024] {
            let exchange = Exchange::new(operation, &bytes, pipe_in, pipe_out, 1024, 1024).unwrap();
            let mut env = std::collections::BTreeMap::new();
            exchange.configure(&mut env);
            let offer = || Receiver::parse(operation, &env[ENV], 1024, 1024).map(Some);
            let wire = exchange.input(&bytes);
            let mut out = Vec::new();
            let failed =
                report_query::serve(offer(), wire, &mut out, |_| -> Result<Value, String> {
                    Err("source mismatch".into())
                });
            assert_eq!(failed, Err("source mismatch".into()));
            assert!(out.is_empty());
            report_query::serve(offer(), wire, &mut out, |input| {
                let decoded: Value = serde_json::from_reader(input).unwrap();
                assert_eq!(decoded, original);
                Ok(decoded)
            })
            .unwrap();
            assert_eq!(wire.len() == 80, pipe_in == 80);
            assert_eq!(out.len() == 80, pipe_out == 80);
            assert_eq!(exchange.finish(out).unwrap(), bytes);
        }
    }
}

#[test]
fn retained_report_must_identify_the_requested_git_revision() {
    let commit = "1".repeat(40);
    let tree = "2".repeat(40);
    for (other_commit, other_tree) in [
        ("3".repeat(40), tree.clone()),
        (commit.clone(), "4".repeat(40)),
    ] {
        let result = query(json!({
            "operation":"retained", "profile":".chrono-harness/ci/build.json",
            "platform":{"system":"Linux","machine":"x86_64"},
            "revision":{"commit":commit,"tree":tree},
            "source":{"commit":other_commit,"tree":other_tree,"dirty":false,"error":null},
            "report":"{}", "directory":"/retained"
        }));
        assert!(
            result
                .unwrap_err()
                .contains("differs from requested revision")
        );
    }
}

#[test]
fn stream_listing_requires_a_complete_original_report() {
    assert!(query(json!({"operation":"streams","report":"{\"operations\":[]}"})).is_err());
    assert!(query(json!({"operation":"platform","profile":"extra"})).is_err());
    let actual = query(json!({"operation":"platform"})).unwrap();
    assert!(actual["machine"].is_string() && actual["system"].is_string());
}
