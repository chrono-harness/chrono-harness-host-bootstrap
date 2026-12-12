#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -eq 0 ]]; then
  if [[ ${GITHUB_ACTIONS:-} == true && -n ${CHRONO_CI_HOST_BOOTSTRAP_EXECUTABLE:-} ]]; then
    install_command=("$CHRONO_CI_HOST_BOOTSTRAP_EXECUTABLE")
  elif command -v mise >/dev/null 2>&1; then
    install_command=(mise exec -- chrono-host-bootstrap)
  else
    echo 'Install mise and run mise trust in the checkout' >&2
    exit 1
  fi
  declaration=$(jq -er '.collection.bootstrap[1:][]' .chrono-harness/ci/units.json)
  while IFS= read -r argument; do install_command+=("$argument"); done < <(printf '%s\n' "$declaration")
  "${install_command[@]}"
  export PATH="$PWD/.chrono-harness/bin:$PATH"
  export CHRONO_CHECK_SOURCE=${CHRONO_CHECK_SOURCE:-local}
  exec .chrono-harness/bin/chrono-harness check
fi
if [[ $# == 1 && $1 == --native ]]; then
  exec chrono-host-bootstrap native-scratch run /bin/bash ./check.sh --native-in-directory
fi
if [[ $# -ne 1 || $1 != --native-in-directory ]]; then
  echo 'usage: ./check.sh [--native]' >&2
  exit 2
fi
scratch=${CHRONO_NATIVE_SCRATCH:?missing native check directory}
export TMPDIR="$scratch"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$scratch/cargo}"
cargo fmt --check --manifest-path crates/host-bootstrap/Cargo.toml
product=crates/host-bootstrap/Cargo.toml
cargo build --locked --bin chrono-host-bootstrap --message-format=json-render-diagnostics --manifest-path "$product" > "$scratch/cargo.jsonl"
cargo fmt --check --manifest-path crates/host-bootstrap-tests/Cargo.toml
cargo test --locked --manifest-path crates/host-bootstrap-tests/Cargo.toml
# Select the candidate from this Cargo invocation, including nondefault target directories.
bootstrap=$(chrono-harness compiler-output-v1 select-cargo-bin "$(pwd -P)/$product" < "$scratch/cargo.jsonl")
library=$("$bootstrap" select-native-cargo-library "$(pwd -P)/$product" "$scratch/cargo.jsonl")

src=crates/host-bootstrap/src
tests=crates/host-bootstrap-tests/tests
binding_modules=(compiler.rs bindings.rs download.rs codec.rs descriptors.rs shared.rs retention.rs native_policy.rs verified_cargo.rs proved_build.rs artifact_identity.rs construction.rs lifecycle.rs owner.rs profile.rs environment.rs cargo_proofs.rs ci_batch.rs component_check.rs development.rs execution.rs files.rs hosted_setup.rs managed_check.rs original.rs owner_proof.rs registered_methods.rs report_query.rs source.rs template.rs)
native_sources=(src/native_scratch.rs src/lib.rs src/verified_bindings.rs)
"$bootstrap" check-compiler-sources native "$library" "${native_sources[@]}" "${binding_modules[@]/#/src/}"

prove() {
  "$bootstrap" run-compiler-proof "$scratch" "$1" "${VERUS:-verus}" "$2"
}
collect() {
  local operation=$1
  shift
  "$bootstrap" collect-compiler-proof "$scratch" "$operation" "${VERUS:-verus}" \
    0.2026.11.22.1ce6a59 1ce6a59bd72713cf486a7660097fe5ac57519617 "$@" |
    python3 -c 'import json, sys; print(json.dumps(json.load(sys.stdin)["verification-results"]))' || {
      echo "E_VERUS_COVERAGE: $operation" >&2
      return 1
    }
}

prove verify.bootstrap-bindings "$src/verified_bindings.rs"
prove verify.bootstrap-bindings-tests "$tests/verified_bindings.rs"
prove verify.bootstrap-cargo-tests "$tests/verified_cargo.rs"

included="$tests/../../host-bootstrap/src"
collect verify.bootstrap-bindings "$src/verified_bindings.rs" "$src/main.rs" "$src/bin/chrono-native-maintain.rs" "${binding_modules[@]/#/$src/}"
collect verify.bootstrap-bindings-tests "$tests/verified_bindings.rs" "$included/verified_bindings.rs" "$included/main.rs" "$included/bin/chrono-native-maintain.rs" \
  "${binding_modules[@]/#/$included/}" "$tests/support/expect.rs" \
  "$tests/proof_support/host-bootstrap/construction.rs" "$tests/proof_support/host-bootstrap/owner.rs" \
  "$tests/proof_support/host-bootstrap/original.rs" "$tests/bindings.rs" "$tests/native_scratch.rs" "$tests/template.rs" "$tests/compiler_query.rs" "$tests/support/tool.rs"
collect verify.bootstrap-cargo-tests "$tests/verified_cargo.rs" "$included/verified_cargo.rs" \
  "$included/proved_build.rs" "$included/artifact_identity.rs" "$tests/support/expect.rs" "$tests/registered_methods.rs"
