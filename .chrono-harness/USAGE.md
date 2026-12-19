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

The default `pinned` policy reads [the mise recipe](../.config/mise/conf.d/chrono-harness.toml). The `tool_versions` template answer selects stable, preview or an exact tag for each tool. To try each selected organization tool's latest prerelease, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. Replace `preview` with `stable` or an exact `v` tag as needed. Rerun ordinary setup to restore the repository selection. Branches, tags and detached HEAD follow the same rules.

## Install CI tools without mise

This repository's CI invokes the fixed component Action's `chrono-host-bootstrap ci-install-tools-v1`. [units.json](ci/units.json) registers component mappings and order. With arguments, the local `./check.sh` delegates to the Rust program using that registration.

Run `sh .chrono-harness/ci/install.sh` from the root, or pass its absolute path from another host. The launcher selects the pinned v0.1.20-alpha.4 Rust installer from adjacent `seeds/` and creates or updates 15 links in the calling directory. It can start without mise.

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

Running `mise run harness-setup` from the main checkout installs a [pinned worker](maintenance-worker.toml) that checks the [registered cleanup policy](cleanup.json) every two hours. After six continuous idle hours in a linked worktree, the worker checks for consumers and preserves source before removal. Protected directories stay in place and the original branch survives. To recover work, use the original commit, index and working tree references in the receipt. Follow the [recovery steps](https://github.com/chrono-harness/chrono-harness-worktree/blob/98d0412d0e592fe695b57eb4891f10f7736e0a91/README.md#determine-when-a-worktree-can-be-removed).

CI and linked checkouts skip installation. To skip it once, run `CHRONO_WORKTREE_TIMER=off mise run harness-setup`. To stop an existing service, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` from the main checkout.
