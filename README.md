# chrono-harness-host-bootstrap

[简体中文](README.zh-CN.md) · [Setup](.chrono-harness/USAGE.md) · [Build reports](#query-a-build-report) · [Compiler evidence](#verify-compiler-inputs) · [Recovery](#retain-and-recover-check-results)

Prepare a host’s tools from its registered recipe. Follow the [setup guide](.chrono-harness/USAGE.md) and run `mise run harness-setup` to select the latest stable releases of the chosen organization commands. Then run `mise exec -- ./check.sh` to link the check tools and verify affected tool bindings, Cargo modules and consumers. Rust and Verus keep their registered versions.

## Migrate to 0.2.0

Use the following format for the file named by tool_bindings_registry. Include supported platforms only. Keep the rust_toolchain installation choice in the build profile.

```json
{"schema":"chrono-bootstrap-toolchains/v2","platforms":{"Darwin/arm64":{"tools":{"cargo":"rustup","rustc":"rustup"}},"Linux/x86_64":{"tools":{"cargo":"rustup","rustc":"rustup"}}}}
```

For direct declarations use the same tools object as tool_bindings and retain native_platform. Remove digests, path pins and exact versions. Upgrade declarations and reader together. Record version output for this invocation and check capabilities through actual builds. Detected replacements and mismatched earlier execution evidence fail verification. Continue to verify downloads against release metadata.

## Prepare a host

Before starting a build, put the registered `chrono-judge-registration` on PATH. The original integration used v0.1.0-alpha.1. For an initial build, a report inspection or a proof build, bootstrap passes the original bytes of the pinned or current project registration to `execution-methods`, selects the Rust toolchain and runs the registered operation.

When calling Registration, FILEMAP and Runner for methods, closure, compiler output and one evidence frame, Bootstrap uses a private [chrono-bulk](https://github.com/chrono-harness/chrono-harness-runner/tree/6987f8bd72036b7e46fa0acec9380b03c667067d/crates/bulk) exchange per process. Install receivers that understand `CHRONO_BULK_V1` for large transfers. Small JSON stays on the pipe. At 64 MiB or over the offered pipe budget, each direction independently sends an 80-byte receipt. Validate the process, channel, original length, identity and digest before decoding. Keep the 64 MiB project limit, 128 MiB single evidence frame including LF and 8 MiB bound on individual compiler originals. Other negotiated payloads are bounded by 256 MiB and the caller's smaller limit.

For `original-report-v1` and `validate-cargo-proof-originals`, supply an exchange with the same command name or keep using stdin and stdout directly. When a transfer fails, retain the diagnostic, discard the exchange and correct the original failure. Do not retry the same call over a different channel.

Releases are built separately for Linux x86_64 and macOS arm64. To install or roll back, fetch the binary and `SHA256SUMS` from the **same tag** and verify the digest for your platform.

Hosts that upgrade a lifecycle owner or reuse an earlier build also need `chrono-worktree` with `adopted-owner-v1` on PATH. Worktree checks its deployment state. Bootstrap compares the returned staging record with its build report and the selected executable. Ordinary first builds and standalone Cargo-Verus compilations use their own registered tools.

Bootstrap builds independently. Both Cargo projects resolve sources from this repository and crates.io. For host builds, `chrono-harness` on PATH checks compiler output and retained process evidence and manages registered artifacts. Native children inherit Unix descriptors so active children keep their leases even if bootstrap exits early. Hosts with `.chrono-harness/logging.json` use the installed `chrono-diagnostics cli-events-v1` for rolling logs.

<a id="构建报告查询"></a>
## Query a build report

Run this read-only query from the host root to see the platform.

```sh
printf '%s\n' '{"operation":"platform"}' | chrono-host-bootstrap original-report-v1
```

Pass one JSON object on stdin. Success returns JSON on stdout and exits 0. Failure explains the cause on stderr and exits 2. Check the input against the operation before retrying.

| `operation` | Other fields | Result |
| --- | --- | --- |
| `checkout` | Host-relative `profile` | Current Git source and platform, full original UTF-8 report, verified install target and digest, and stream descriptors |
| `retained` | `profile`, `platform`, `source`, original `report` text and absolute stream `directory` | Install and stream digests checked against registration and both original streams. Optional `revision: {"commit":"…","tree":"…"}` reads registration from a pinned Git tree that must match the report source |
| `streams` | Original `report` text | Decoded stdout and stderr paths, lengths and SHA-256 in operation order. No byte verification |
| `source` | None | Current commit, tree, dirty state and observation errors |
| `platform` | None | Running system and machine |

## Install CI tools

Choose the interface that matches what the host supplies.

- **Explicit mise.** With this version of bootstrap installed, run `chrono-host-bootstrap ci-link-tools-v1 MISE TOOL[=FIXED_ENV] ...` from the checkout root. For example, `chrono-host-bootstrap ci-link-tools-v1 mise chrono-harness=CHRONO_CI_HARNESS_EXECUTABLE verus` links the runner exported by the fixed component in GitHub Actions and finds Verus through mise. Elsewhere mise locates both. A missing command triggers an install of `http:TOOL` and one more lookup. The command publishes links in argument order under `.chrono-harness/bin`, appending each parent directory to `GITHUB_PATH` if set. On failure it returns the failing status and keeps previous links. See [component versions and migration](https://github.com/chrono-harness/chrono-harness-host-bootstrap/issues/137).
- **Automatic mise selection.** Run `chrono-host-bootstrap ci-install-tools-v1 TOOL[=FIXED_ENV] ...` with the same pinned binary. Tool names and order come from the host arguments. It uses an existing executable mise. If missing locally, it requests installation and exits 1. In GitHub Actions it downloads the pinned version for the registered platform, checks SHA-256 and removes its temporary installation on completion or failure.
- **Component recipe.** A component's `sh .chrono-harness/ci/install.sh` can delegate to `ci-install-component-v1 REQUEST`. Host JSON supplies temporary `stage_prefix`, pinned checkout-relative `recipe`, ordered `tools` (optionally `TOOL=ENV`), corresponding `fixed_lines` and diagnostic `lines`. GitHub Actions stages and refreshes the recipe, uses or downloads and verifies mise, then installs and binds each tool with `mise -C`. Local checkouts use the current directory. Each linked tool's actual directory can go to `GITHUB_PATH`. The launcher passes its name via `CHRONO_PUBLIC_SH_ENTRY`. Failures preserve command diagnostics, status and completed file operations.

### Reuse Rustup archives in hosted setup

```sh
chrono-host-bootstrap ci-hosted-setup-v1 PACKAGE_REQUEST --rustup-archive-cache .chrono-harness/cache/rustup/
```

Use the checkout root, an absolute checkout-owned `RUSTUP_HOME`, and a dedicated directory under `.chrono-harness/cache/`. Use an exact numbered Rust version with `profile = "minimal"` in the mise recipe. The option supports the native Linux x86-64 and macOS arm64 targets on the official Rust distribution server. Let mise and Rustup use the provided home and the native host target.

Restore the archive directory before setup. Bootstrap reads the selected mise recipe, verifies the official channel manifest against its checksum, and rechecks each restored archive against that manifest. It downloads missing or damaged archives and supplies them to the usual mise/Rustup install. Rustup verifies and consumes its private download entries. The digest-named files in the archive directory remain available to the host's existing download cache. For Cargo cache identity use the actual compiler and Cargo executables and the installed Rustup metadata under `$(rustc --print sysroot)/lib/rustlib/` (`multirust-channel-manifest.toml` and `multirust-config.toml`).

## Bind a GitHub template

Run `chrono-host-bootstrap prepare-template` at the repository root. Bootstrap identifies the declared GitHub origin, obtains the default branch from a matching Actions event or remote HEAD and updates the two identity fields in `.chrono-harness/template-answers.yml`.

1. A source template can pass `--template-repository OWNER/REPO`. In that repository, the current checkout's workflow target sets the answers and PR base. All registered platforms must agree.
2. At first local setup in a derived repository, bootstrap reads every applicable workflow from `.chrono-harness/config.json`, directly or through platform configurations. A `target_branch` equal to the template's former development branch follows the derived default. Custom targets and existing bindings for this repository stay in place. A write failure rolls back the bindings already changed in this attempt.
3. With `chrono-pr`, local `pr-policy.json` generates `pr.json`. Common `required_checks` keep their order. The optional `additional_required_checks_by_repository` map appends checks matching the origin, for example `{"owner/template":["Harness setup"]}`. With `chrono-instructions`, setup calls the installed `sync-rules`.
4. GitHub Actions only generates the current job's PR binding and uses committed answers and rules. Success prints the repository and branch and exits 0. Input or command errors go to stderr with exit 2. Correct the registration or write failure and rerun setup.

## Verify compiler inputs

For a standalone native library, run `chrono-host-bootstrap select-native-cargo-library ABSOLUTE_MANIFEST CARGO_JSONL` against the original stdout of this build. Supply UTF-8 JSON with absolute artifact paths. The selector decodes the entire input, then requires `reason` equal to `compiler-artifact`, a literal manifest match and `target.kind` exactly `["lib"]`. Across all matching records there must be one `.rmeta` filename, counting repeats. Success prints a single dep-info stem, retaining the directory and stripping a leading `lib` and trailing `.rmeta`. Read, decode and selection failures exit 1 with `E_VERUS_COVERAGE`.

- Run `chrono-host-bootstrap check-compiler-sources native STEM SOURCE...` to read the matching `.d` and check every declared source. Rust path comparison, regular file checks and canonicalization use the OS. Identical paths allow direct source checks. Otherwise the header must point to a regular file resolving to the selected dep-info.
- Run `chrono-host-bootstrap check-compiler-sources proof LIBRARY SOURCE...` to check the target and the actual path, length and SHA-256 of every declared source against the library's `.d`, in compiler order.

Both modes use `chrono-harness compiler-output-v1` on PATH and report `E_VERUS_COVERAGE` on rejection. They derive mode, output and ordered source list from the full arguments. Native checks obtain rustc's original target stem through `dependency-header`. When reusing Cargo cache, directory aliases and `..` must resolve to the very same regular dep-info file. A hard link elsewhere or a symlink to that file fails.

### Collect standalone Verus proofs

After all compilers finish, keep each operation's separate report and library. Run `chrono-host-bootstrap check-compiler-proof VERSION COMMIT STDOUT_JSON LIBRARY SOURCE...`. Bootstrap requires a nonempty regular library. The runner checks version, commit and whole-root results with `proof-rows`, then target, paths, byte counts and digests with `dependency-matches`. Success returns the original report bytes. Missing or mismatched evidence gives `E_VERUS_COVERAGE`. Collect each required operation from this run's dedicated output directory.

To associate a proof with an operation, create an isolated scratch directory for this run. At the repository root set the operation, verifier executable, version, commit, source root and additional sources.

```sh
chrono-host-bootstrap run-compiler-proof "$scratch" "$operation" "$verus" "$root"
chrono-host-bootstrap collect-compiler-proof "$scratch" "$operation" "$verus" "$version" "$commit" "$root" "${additional_sources[@]}"
```

The first invocation creates an exclusive operation directory and retains process originals, library and dep-info digest. The second checks operation, root, executable, original command line and this run's evidence. Success returns original report bytes. A gap or mismatch produces `E_VERUS_COVERAGE`. The host isolates writes, cleans up scratch and selects, verifies and installs Verus. Results depend on actual process, compiler, filesystem and digest behavior.

### Collect Cargo proofs

When builds and proofs share dependencies, register packages, libraries and library-type `[[example]]` targets in the repository's Cargo workspace. Commit one `Cargo.lock`. Choose the packages to verify. For example, from a host with `identifiers` and `verifier`, supply an existing per-run scratch directory, the Verus distribution's `cargo-verus` and the workspace root manifest.

```sh
chrono-host-bootstrap run-cargo-proofs "$scratch" verify-packages "$cargo_verus" crates/proofs/Cargo.toml identifiers verifier
chrono-host-bootstrap collect-cargo-proof "$scratch" verify-packages "$cargo_verus" crates/proofs/Cargo.toml verifier "$version" "$commit" crates/proofs/verifier/Cargo.toml crates/proofs/verifier/src/lib.rs
```

Cargo metadata identifies targets. The executor compiles serially in a fresh target directory using the workspace lockfile. Collect once per required root, appending any other bound sources after the root path. Success returns that root's original Verus JSON. A different invocation, root, stream, library, verification metadata or recorded compiler input exits 1 with `E_VERUS_COVERAGE`.

For file-level registration and review after scratch cleanup, use `collect-cargo-proof-original` with the same arguments. It emits a Cargo receipt reference, target, library identity, original dep-info and root report SHA-256. Keep the referenced receipt and original stdout once per compilation across roots. Pass these, the version, commit and each pinned candidate source's size and SHA-256 to `validate-cargo-proof-originals` on stdin. It checks the original command, serial Cargo targets, whole-root reports and compiler inputs. Success maps root paths to report digests. A source mismatch exits nonzero.

The `.d` contains rustc's source and binary dependencies and checksums. Validation checks `.rmeta`, `.vir` and `.rlib` against their contents at production. Verify final linkage of a built `.rlib` at the link step. Original stdout, stderr, receipt and Cargo target live in the caller's scratch directory until cleanup after collection.

<a id="本地检查的保留窗口"></a>
## Retain and recover check results

A full local check publishes `.chrono-harness/state/collection/check.json`. Within **24 hours**, copy any report and referenced originals you need outside the checkout and read them back. The project judge reads the Verus libraries and dependency files. Each operation releases them after success.

Run `mise run harness-maintain-checks` for one maintenance round. An expired successful report can be released once reading and delivery finish. Later rounds reclaim unreferenced originals. Expired files still occupy disk until a business event or explicit maintenance triggers collection.

<a id="原生检查的临时编译目录"></a>
## Manage native scratch space

Run `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]` from the host root. Read the dedicated absolute directory under `target/native-checks/` from `CHRONO_NATIVE_SCRATCH`. Stderr gives the path before launch. Success releases this directory. On failure, copy diagnostics during the host retention window. The caller manages any external Cargo target.

With a `temporary` recipe, `./check.sh --native` allocates a `check-` directory under `.chrono-harness/state/native-check` or `.chrono-harness/native-check`, with one ownership marker and one usage lock per directory. Normal completion reclaims it once readers leave. Failure preserves the exit status and refreshes retention. Before the next allocation the policy retains directories for 24 hours from the latest modification anywhere inside.

Automatic maintenance takes an exclusive file lock on `/`. A parent that holds it passes the descriptor via `CHRONO_PROCESS_FDS` to sequential children. Collection requires complete ownership, an untracked directory and exclusive access. Idle time must meet the longer of 21600 seconds and host retention. Rewriting any member resets the window. The tool skips links and old directories without complete markers and keeps no per-file inventory.

Register `chrono-host-bootstrap native-scratch maintain 86400` to allow cleanup 24 hours after the last write or failure once the final lock holder exits. Supply positive integer seconds. Git index and HEAD checks protect tracked paths. Identity mismatches also retain directories. Eligible material is reclaimed in the next round that successfully handles it.

In scheduled environments without installed tools, older runner worktrees can launch the release file `chrono-native-maintain-<platform>`. It accepts the original retention seconds and uses the same implementation as `native-scratch maintain-legacy`. After success the host uses its existing allocator link for newer directories.

## Product requirements

Update behavior, acceptance criteria and prerequisites with the implementation PR. Run `mise exec -- chrono-spec list host-bootstrap` from the project entry repository. See the [catalog](spec/catalog.json) and [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md).
