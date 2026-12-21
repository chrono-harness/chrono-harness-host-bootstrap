//! Bootstrap configuration rejects duplicate JSON members before decoding typed declarations.
#[cfg(verus_keep_ghost)]
use super::artifact_identity::equal_text as same_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity::equal_text as same_text;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub const DUPLICATE_HEADER: &'static str = "duplicate entry with key ";

fn json_diagnostic(message:&str, header: Option<&str>, member: Option<&str>, location: Option<&str>)
    -> (out:String)
    ensures out@ == match (header,member,location) {
        (Some(label),Some(key),Some(at)) if label@ == DUPLICATE_HEADER@ =>
            "duplicate JSON member "@ + key@ + " at line "@ + at@,
        _ => message@,
    },
{
    let Some((key,at)) = duplicate_member(header,member,location) else {
        return message.to_string();
    };
    let mut reason = "duplicate JSON member ".to_string();
    reason.push_str(key);
    reason.push_str(" at line ");
    reason.push_str(at);
    reason
}

/// Serde supplies the message and location. The literal decoder supplies the original member name.
pub fn duplicate_member<'a>(
    header: Option<&str>, member: Option<&'a str>, location: Option<&'a str>,
) -> (out: Option<(&'a str, &'a str)>)
    ensures out == match (header, member, location) {
        (Some(label), Some(key), Some(at)) if label@ == DUPLICATE_HEADER@ => Some((key, at)),
        _ => None,
    },
{
    match (header, member, location) {
        (Some(label), Some(key), Some(at)) if same_text(label, DUPLICATE_HEADER) => Some((key, at)),
        _ => None,
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1f1d940ff17408c12a2b64cd27f102d3e05faf5f538ac6e789372eebdaeed1f3 Extract serde locations and litrs keys for json_diagnostic.
pub fn json(bytes: &[u8]) -> Result<Value, String> {
    let value: serde_yaml_ng::Value =
        serde_json::from_slice(bytes).map_err(|error: serde_json::Error| {
            let message = error.to_string();
            let (body, location) = message.rsplit_once(" at line ").unzip();
            let (header, quoted) = body
                .and_then(|text| text.split_at_checked(DUPLICATE_HEADER.len()))
                .unzip();
            let member = quoted.and_then(|text| litrs::StringLit::parse(text).ok());
            json_diagnostic(
                &message,
                header,
                member.as_ref().map(|key| key.value()),
                location,
            )
        })?;
    serde_json::to_value(value).map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;

#[cfg(not(verus_keep_ghost))]
// verus-boundary d8cc272b5cae490c11007a0330265806e3ce2f1855d56aa46ab7d76229ebdddf Deserialize a borrowed serde_json value into a caller-selected native type.
pub(crate) fn typed<T: serde::de::DeserializeOwned>(value: &Value) -> Result<T, String> {
    serde_json::from_value(value.clone()).map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 07e84e8af8a192d4d1a18cf88b8da235243cdbd3c171297d4a66008963552655 Deserialize the duplicate-checked JSON value into the requested Rust type.
pub fn decode<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    serde_json::from_value(json(bytes)?).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 14f04dfb1251e849451f3f32a63f34783c98581ebbf6038be24e82f89cabca0c Serialize native values using JCS and encode their sha2 digest.
pub fn digest<T: serde::Serialize>(value: &T) -> Result<String, String> {
    Ok(crate::files::sha256(
        &serde_jcs::to_vec(value).map_err(|e| e.to_string())?,
    ))
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub struct ProcessResult {
    pub stdout_bytes: Vec<u8>,
    pub stderr_bytes: Vec<u8>,
    pub failure: Option<String>,
    pub exit_code: i32,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d572455f3db10618821e02139bdfdf0436397d1215571ca0c5b142d4daf6426d Serialize the runner expand-process request and decode its nested result.
pub fn expanded_process(value: &Value) -> Result<ProcessResult, String> {
    crate::compiler::query::<Result<_, String>>(
        "judge-evidence-v1",
        &serde_json::json!({"operation":"expand-process","process":value}),
    )?
}
