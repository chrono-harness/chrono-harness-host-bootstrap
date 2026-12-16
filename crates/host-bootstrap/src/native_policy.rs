//! Decisions used by native scratch disposal. Git, clock and lock observations come from the caller.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Record a terminating signal as its negative number in the native process receipt.
pub fn process_exit(code: Option<i32>, signal: Option<i32>) -> (out: Option<i32>)
    ensures
        code is Some ==> out == code,
        code is None && signal is Some && signal.unwrap() > 0
            ==> out is Some && out.unwrap() == -signal.unwrap(),
        code is None && (signal is None || signal.unwrap() <= 0) ==> out is None,
{
    match code {
        Some(value) => Some(value),
        None => match signal {
            Some(value) => if value > 0 { Some(-value) } else { None },
            None => None,
        },
    }
}

/// Translate a Unix child observation into the exit code returned to the calling shell.
pub fn shell_exit(code: Option<i32>, signal: Option<i32>) -> (exit: u8)
    ensures exit as int == match code {
        Some(value) => if 0 <= value <= 255 { value as int } else { 1int },
        None => match signal {
            Some(value) => if 1 <= value <= 127 { 128 + value as int } else { 1int },
            None => 1int,
        },
    },
{
    match process_exit(code, signal) {
        Some(status) if 0 <= status && status <= 255 => status as u8,
        Some(status) if code.is_none() && -127 <= status && status < 0 => (128 - status) as u8,
        _ => 1,
    }
}

/// A keep interval beyond u64::MAX exceeds every representable positive directory age.
pub fn retention_digit(prefix: u64, digit: u8) -> (next: u64)
    requires digit < 10,
    ensures next as int == if prefix as int * 10 + digit as int <= u64::MAX as int {
        prefix as int * 10 + digit as int
    } else { u64::MAX as int },
{
    if prefix <= (u64::MAX - digit as u64) / 10 {
        prefix * 10 + digit as u64
    } else {
        u64::MAX
    }
}

pub open spec fn retention_prefix(bytes: Seq<u8>) -> Option<(int, bool)>
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        Some((0int, false))
    } else {
        let previous = retention_prefix(bytes.drop_last());
        let ch = bytes.last();
        match previous {
            Some((value, _)) if 48 <= ch <= 57 => {
                let next = value * 10 + ch as int - 48;
                Some((if next <= u64::MAX as int { next } else { u64::MAX as int }, true))
            },
            Some((value, true)) if ch == 95 => Some((value, false)),
            _ => None,
        }
    }
}

/// Match nonempty decimal groups separated by a single underscore.
pub fn retention_magnitude(bytes: &[u8]) -> (result: Option<u64>)
    ensures
        result is Some ==> retention_prefix(bytes@) == Some((result.unwrap() as int, true)),
        result is None ==> !(exists|value: int| retention_prefix(bytes@) == Some((value, true))),
{
    let mut i = 0;
    let mut state: Option<(u64, bool)> = Some((0, false));
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            match state {
                Some((v, b)) => retention_prefix(bytes@.take(i as int)) == Some((v as int, b)),
                None => retention_prefix(bytes@.take(i as int)) == None,
            },
        decreases bytes.len() - i,
    {
        let ch = bytes[i];
        proof {
            assert(bytes@.take(i as int + 1).drop_last() == bytes@.take(i as int));
            assert(bytes@.take(i as int + 1).last() == ch);
        }
        state = match state {
            Some((v, _)) if 48 <= ch && ch <= 57 => Some((retention_digit(v, ch - 48), true)),
            Some((v, true)) if ch == 95 => Some((v, false)),
            _ => None,
        };
        i += 1;
    }
    proof { assert(bytes@.take(i as int) == bytes@); }
    match state { Some((v, true)) => Some(v), _ => None }
}

/// Skip unrelated names and protected Git inputs before opening a candidate.
pub fn candidate(generated: bool, git_protected: bool) -> (allow: bool)
    ensures allow == (generated && !git_protected),
{ generated && !git_protected }

/// Maintenance needs both an elapsed retention interval and six hours of inactivity.
pub fn temporary_idle(elapsed: Option<u64>, keep: u64) -> (ready: bool)
    ensures ready == match elapsed {
        None => false,
        Some(age) => age >= 21600 && age >= keep,
    },
{
    match elapsed {
        None => false,
        Some(age) => age >= 21600 && age >= keep,
    }
}

/// None is used only by the successful command that owns the directory.
pub fn time_ready(keep: Option<u64>, elapsed: Option<u64>) -> (ready: bool)
    ensures ready == match keep {
        None => true,
        Some(seconds) => seconds > 0 && match elapsed { Some(age) => age >= seconds, None => false },
    },
{
    match (keep, elapsed) {
        (None, _) => true,
        (Some(seconds), Some(age)) => seconds > 0 && age >= seconds,
        _ => false,
    }
}

/// A partial signature is sufficient only while the marker is the sole entry.
/// A missing signature can be recovered only for an empty directory.
pub fn marker_owned(complete: bool, matching_prefix_only: bool, missing_empty: bool) -> (owned: bool)
    ensures owned == (complete || matching_prefix_only || missing_empty),
{ complete || matching_prefix_only || missing_empty }

/// All three observations are made under the business gate before deleting members.
pub fn removable(exclusively_held: bool, owned: bool, same_directory: bool) -> (allowed: bool)
    ensures allowed == (exclusively_held && owned && same_directory),
{ exclusively_held && owned && same_directory }
}
