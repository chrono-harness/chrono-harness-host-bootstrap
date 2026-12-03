#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -eq 0 ]]; then
  /bin/sh .chrono-harness/ci/install.sh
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
if [ "$(uname -s)" = Linux ]; then
  cat > "$scratch/trace-cc" <<'LINKER'
#!/bin/sh
trace=$(mktemp "$TMPDIR/link-trace.XXXXXXXX")
printf '%s\n' "$@" > "$trace.argv"
/usr/bin/cc -Wl,--trace "$@" > "$trace"
status=$?
cat "$trace"
exit "$status"
LINKER
  chmod 700 "$scratch/trace-cc"
  export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-C linker=$scratch/trace-cc"
fi
export RUSTC_LOG=rustc_codegen_ssa::back::link=info
cargo build --locked --message-format=json-render-diagnostics --manifest-path "$product" > "$scratch/cargo.jsonl" 2>"$scratch/product-link.log" || { status=$?; cat "$scratch/product-link.log" >&2; exit "$status"; }
cargo fmt --check --manifest-path crates/host-bootstrap-tests/Cargo.toml
cargo test --locked --manifest-path crates/host-bootstrap-tests/Cargo.toml 2>"$scratch/tests-link.log" || { status=$?; cat "$scratch/tests-link.log" >&2; exit "$status"; }
# Select the candidate from this Cargo invocation, including nondefault target directories.
bootstrap=$(chrono-harness compiler-output-v1 select-cargo-bin "$(pwd -P)/$product" < "$scratch/cargo.jsonl")
"$bootstrap" ci-install-table-v1 manager > "$scratch/manager.expected"
sed -n '/^ci_install_choice() {$/,/^}$/p' .chrono-harness/ci/install.sh > "$scratch/manager.actual"
cmp "$scratch/manager.expected" "$scratch/manager.actual"
python3 -B .chrono-harness/ci/test_install.py
library=$("$bootstrap" select-native-cargo-library "$(pwd -P)/$product" "$scratch/cargo.jsonl")

src=crates/host-bootstrap/src
tests=crates/host-bootstrap-tests/tests
binding_modules=(compiler.rs bindings.rs download.rs codec.rs descriptors.rs shared.rs retention.rs native_policy.rs verified_cargo.rs proved_build.rs artifact_identity.rs construction.rs lifecycle.rs owner.rs profile.rs environment.rs cargo_proofs.rs execution.rs files.rs original.rs owner_proof.rs registered_methods.rs report_query.rs source.rs template.rs)
native_sources=(src/native_scratch.rs src/lib.rs src/verified_bindings.rs)
"$bootstrap" check-compiler-sources native "$library" "${native_sources[@]}" "${binding_modules[@]/#/src/}"

prove() {
  "$bootstrap" run-compiler-proof "$scratch" "$1" "${VERUS:-verus}" "$2"
}
collect() {
  local operation=$1
  shift
  "$bootstrap" collect-compiler-proof "$scratch" "$operation" "${VERUS:-verus}" \
    0.2026.11.22.1ce6a59 1ce6a59bd72713cf486a7660097fe5ac57519617 "$@" || {
      echo "E_VERUS_COVERAGE: $operation" >&2
      return 1
    }
}

prove verify.bootstrap-bindings "$src/verified_bindings.rs"
prove verify.bootstrap-bindings-tests "$tests/verified_bindings.rs"
prove verify.bootstrap-cargo-tests "$tests/verified_cargo.rs"

included="$tests/../../host-bootstrap/src"
collect verify.bootstrap-bindings "$src/verified_bindings.rs" "$src/main.rs" "${binding_modules[@]/#/$src/}"
collect verify.bootstrap-bindings-tests "$tests/verified_bindings.rs" "$included/verified_bindings.rs" "$included/main.rs" \
  "${binding_modules[@]/#/$included/}" "$tests/support/expect.rs" \
  "$tests/proof_support/host-bootstrap/construction.rs" "$tests/proof_support/host-bootstrap/owner.rs" \
  "$tests/proof_support/host-bootstrap/original.rs" "$tests/bindings.rs" "$tests/template.rs" "$tests/compiler_query.rs" "$tests/support/tool.rs"
collect verify.bootstrap-cargo-tests "$tests/verified_cargo.rs" "$included/verified_cargo.rs" \
  "$included/proved_build.rs" "$included/artifact_identity.rs" "$tests/support/expect.rs" "$tests/registered_methods.rs"

python3 - "$scratch/product-link.log" "$scratch/tests-link.log" <<'OBSERVE'
import hashlib
import json
from pathlib import Path
import os
import re
import shlex
import shutil
import subprocess
import sys

def command(*args):
    return subprocess.check_output(args, text=True).strip()

def observe(path):
    path = Path(path).absolute()
    if not path.is_file():
        print(json.dumps({"missing": str(path)}))
        return
    links = []
    resolved = Path(path.anchor)
    for part in path.parts[1:]:
        resolved = resolved / part
        while resolved.is_symlink():
            target = os.readlink(resolved)
            links.append([str(resolved), target])
            resolved = Path(os.path.normpath(resolved.parent / target))
    with path.open("rb") as f:
        digest = hashlib.sha256()
        for block in iter(lambda: f.read(1 << 20), b""):
            digest.update(block)
    print(json.dumps({"path": str(path), "resolved": str(resolved),
                      "links": links, "length": path.stat().st_size, "sha256": digest.hexdigest()}))

paths = set()
sysroot = Path(command("rustc", "--print", "sysroot"))
sdk = Path(command("xcrun", "--show-sdk-path")) if sys.platform == "darwin" else None
system_libraries = set()
link_commands = 0
for log in sys.argv[1:]:
    for line in Path(log).read_text().splitlines():
        if "rustc_codegen_ssa::back::link " not in line or "-o" not in line:
            continue
        argv = shlex.split(line)
        link_commands += 1
        for index, arg in enumerate(argv):
            if arg.startswith(str(sysroot) + "/") and Path(arg).is_file():
                paths.add(arg)
            if arg.startswith("-l") and len(arg) > 2:
                system_libraries.add(arg[2:])
            if arg == "-isysroot":
                sdk = Path(argv[index + 1])
print(json.dumps({"link_commands": link_commands, "sysroot": str(sysroot),
                  "sdk": str(sdk), "libraries": sorted(system_libraries)}))
if sdk:
    for tool in ("cc", "clang", "ld", "ar"):
        paths.add(command("xcrun", "--find", tool))
else:
    trace_dir = Path(sys.argv[1]).parent
    traces = list(trace_dir.glob("link-trace.*"))
    print(json.dumps({"actual_link_driver_calls": sum(p.suffix == ".argv" for p in traces)}))
    for trace in traces:
        for line in trace.read_text().splitlines():
            path = Path(line.strip().split("(", 1)[0])
            if path.is_absolute() and path.is_file() and not str(path).startswith(str(Path(sys.argv[1]).parent) + "/"):
                paths.add(os.path.normpath(path))
    for name in ("cc", "ld", "as", "ar"):
        path = shutil.which(name)
        if path:
            paths.add(path)
    paths.add(command("/usr/bin/cc", "-print-prog-name=collect2"))
for tool in ("cargo", "rustc", "rustfmt"):
    paths.add(command("rustup", "which", tool))
for tool in ("git", "bash", "rustup", "cargo", "rustc", "mise", "cc", "ar", "verus", "chrono-host-bootstrap"):
    tool_path = shutil.which(tool)
    if tool_path:
        paths.add(tool_path)
paths.update(("/bin/bash", "/usr/bin/git"))
# The same absolute Git program identifies both macOS host policies.
print(json.dumps({"system_git_version": command("/usr/bin/git", "--version")}))
for name in sorted(system_libraries) if sdk else []:
    path = sdk / "usr/lib" / ("lib" + name + ".tbd")
    paths.add(str(path))
    if path.is_file():
        for install_name in re.findall(r"/usr/lib/system/lib[A-Za-z0-9_+.\-]+[.]dylib", path.read_text()):
            member = sdk / (install_name[1:-len(".dylib")] + ".tbd")
            paths.add(str(member))
verus = Path(shutil.which('verus')).resolve()
bundle = ['verus','rust_verify','z3','vstd.vir','libvstd.rlib','libverus_builtin.rlib']
bundle += ['libverus_builtin_macros','libverus_state_machines_macros']
suffix = '.dylib' if sdk else '.so'
bundle = [item + suffix if item.endswith('macros') else item for item in bundle]
paths.update(str(verus.parent / item) for item in bundle)
paths.update(str(path) for path in (sysroot / 'lib').glob('librustc_driver-*'))
print(json.dumps({'verus_dir':str(verus.parent),'versions':{tool:command(tool,'--version') for tool in ('/bin/bash','cargo','rustc','rustfmt','rustup','verus')}}))
for path in sorted(paths):
    observe(path)
OBSERVE
