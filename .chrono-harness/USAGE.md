<a id="chrono-harness-host-bootstrap-使用说明"></a>
# Using chrono-harness-host-bootstrap

[简体中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Project and examples](https://github.com/chrono-harness/chrono-harness-main)

Prepare host tools from a recipe. Target `dev` for everyday development and pull requests. Stable releases come from `main`.

## Start from a fresh checkout

From the repository root, trust the checked-in mise configuration once, then install the selected tools.

```sh
mise trust
mise run harness-setup
```

Run setup at the start of each task. After it refreshes the rules, read [AGENTS.md](../AGENTS.md) or its [CLAUDE.md alias](../CLAUDE.md). Check local reminders with `mise exec -- chrono-pr pr-reminders`. Query GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` using the actual PR number and full head SHA.

## Read command help

For a build of this revision, run `chrono-host-bootstrap --help` for English or `chrono-host-bootstrap --help=zh-CN` for Chinese. Older pinned tools may lack this option. On `E_BOOTSTRAP_ORIGINAL`, check the JSON fields against the [query reference](../README.md#query-a-build-report). On `E_VERUS_COVERAGE`, retain the raw streams and check compiler inputs.

## Choose tool versions

Ordinary setup selects the latest public stable release of each chosen organization command. The [launcher](install-tools.sh) runs the bundled Distribution installer with the fixed Host Release resolver in the [request](installer/request.json). Setup checks installed files and records versions and platform digests in `.chrono-harness/state/tool-selection/versions.toml`. Locate the selected command with `mise which chrono-host-bootstrap`. Rust and Verus stay paired in the [mise recipe](../.config/mise/conf.d/chrono-harness.toml).

For per-command overrides set `tool_versions` in the [template answers](template-answers.yml) and sync the request. For one run use `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` or substitute `stable` or an exact `v` tag. If selection fails before publication, the old receipt remains in use. Correct the input and repeat ordinary setup to restore repository choices. Branches, tags and detached HEAD follow the same rules.

## Local and CI check tools

The request sets `bind_registered` to `false`. Setup in a linked worktree selects commands for mise. Run `mise exec -- ./check.sh` to create or refresh check links before Runner starts. The primary checkout also prepares links when installing its maintenance service.

Local checks call `sh .chrono-harness/ci/install.sh`. The launcher verifies the adjacent Host Bootstrap 0.1.26 seed and uses `ci-install-tools-v1` to publish 15 links under `.chrono-harness/bin/` in the caller’s working directory. From another host use the absolute launcher path. Local use requires mise. With arguments, `./check.sh` delegates to the seed with [the native check recipe](ci/native-check.json).

GitHub Actions runs `ci-install-tools-v1` through the separately [pinned Host Bootstrap Action](ci/fixed-components/action.yml). [units.json](ci/units.json) registers the command order and fixed component outputs. CI can download and verify mise if needed. Dependabot proposes Action updates independently.

The existing `python3 .chrono-harness/ci/test_install.py -v` entry runs two named regressions. Python provides unittest options and display. Each method passes the original installer path to the adjacent Rust test program built from [first_install.rs](../crates/host-bootstrap-tests/tests/support/first_install.rs) with the pinned toolchain and `rustc --edition 2024 -C opt-level=s -C strip=symbols -C panic=abort`. macOS arm64 uses its native target. Linux x86_64 adds `--target x86_64-unknown-linux-musl -C linker=rust-lld`.

<a id="本仓验证"></a>
## Verify changes

Run `mise exec -- ./check.sh` from the repository root. See the [product](../crates/host-bootstrap) and [native tests](../crates/host-bootstrap-tests). The Git change selects production proofs and independent boundary expectations for tool bindings and Cargo modules, plus compiler launch and collection checks for the bootstrap candidate. The GitHub aggregate reads the original unit outputs for the fixed candidate.

The native entry starts builds or tests with `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]`. The child receives a dedicated `CHRONO_NATIVE_SCRATCH` directory. Success allows removal after readers exit. Failure or interruption retains it for 86400 seconds and longer while leased. Copy diagnostics within that window and verify the digest. `mise run harness-maintain-checks` maintains both reports and build directories.

## Switch the managed language

In a clean checkout, select English or Simplified Chinese. Commit the regenerated files and answers together.

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

<a id="工作树自动维护"></a>
## Automatic worktree maintenance

After setup or a tool upgrade, run `mise run harness-bind-scratch` in the primary checkout. It records the absolute path of the selected Host Bootstrap after checking its platform digest. If one service already manages several repositories, use `CHRONO_WORKTREE_TIMER=off mise run harness-setup` before binding. Refresh that service's registered scope when [worktree.json](worktree.json) changes.

For a handed-off and leased worktree, the [adapter](maintain-linked.sh) checks the executable against the primary checkout's selection again and runs `native-scratch maintain 86400` in the target. Check `linked_scratch_maintenance` in the worker report for the result. A missing or stale binding leaves the scratch in place. Repeat setup and binding in the primary checkout. Preserve failed checks for at least 24 hours after the last write. This operation leaves reports and source alone.

Running `mise run harness-setup` from the main checkout installs a [pinned worker](maintenance-worker.toml) that checks the [registered cleanup policy](cleanup.json) every two hours. After six continuous idle hours in a linked worktree, the worker checks for consumers and preserves source before removal. Protected directories stay in place and the original branch survives. To recover work, use the original commit, index and working tree references in the receipt. Follow the [recovery steps](https://github.com/chrono-harness/chrono-harness-worktree/blob/98d0412d0e592fe695b57eb4891f10f7736e0a91/README.md#determine-when-a-worktree-can-be-removed).

CI and linked checkouts skip installation. To skip it once, run `CHRONO_WORKTREE_TIMER=off mise run harness-setup`. To stop an existing service, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` from the main checkout.
