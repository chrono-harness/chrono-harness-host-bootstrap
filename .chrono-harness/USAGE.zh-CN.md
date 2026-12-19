# chrono-harness-host-bootstrap 使用说明

[English](USAGE.md) · [产品指南](../README.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

按配方准备宿主工具。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

## 安装工具与选择版本

首次检出运行 `mise trust` 和 `mise run harness-setup`。本仓默认安装策略为 `pinned`。固定配方读取 [.config/mise/conf.d/chrono-harness.toml](../.config/mise/conf.d/chrono-harness.toml)。模板答案 `tool_versions` 可以为每个工具选择 stable、preview 或精确标签。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 会为已选组织工具安装各自最新测试版，也可以把 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。本仓 CI 用固定组件 Action 提供的 `chrono-host-bootstrap ci-install-tools-v1` 安装检查工具，顺序和组件映射登记在 `.chrono-harness/ci/units.json`。本地 `./check.sh` 将参数交给仓内的 Rust 程序，它读取同一登记。各分支、标签和 detached HEAD 使用相同规则。

独立 CI 安装入口为 `sh .chrono-harness/ci/install.sh`。从其他宿主目录运行时，传入脚本的绝对路径。它在调用方的当前目录安装或更新 15 个链接。启动器从相邻的 `seeds/` 选择固定版本 `v0.1.20-alpha.4` 的 Rust 安装器，可在尚未安装 mise 的宿主上启动。

用 `python3 .chrono-harness/ci/test_install.py -v` 运行原有的两项具名回归。Python 提供 unittest 的选项和展示；两个方法分别把原安装器路径交给相邻的 Rust 测试程序。Rust 源文件是 `crates/host-bootstrap-tests/tests/support/first_install.rs`。在仓库固定的 Rust 工具链上用 `rustc --edition 2024 -C opt-level=s -C strip=symbols -C panic=abort` 编译。macOS arm64 使用本机目标，Linux x86_64 产物使用 `--target x86_64-unknown-linux-musl -C linker=rust-lld`。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。完整规则和本仓开发步骤见[中文指南](../AGENTS.zh-CN.md)。

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 本仓验证

产品位于 [`crates/host-bootstrap`](../crates/host-bootstrap)。原生测试位于 [`crates/host-bootstrap-tests`](../crates/host-bootstrap-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 按 Git 变更选择工具绑定和 Cargo 模块的生产证明、独立边界预期和候选 bootstrap 自己的编译器启动与收集检查。GitHub 汇总读取固定候选的单元原件。

原生检查入口用 `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]` 启动编译或测试。子程序从 `CHRONO_NATIVE_SCRATCH` 取得本次专用目录。成功且读者退出后即可回收；失败或中断的目录保留 86400 秒，仍持租约时继续保全。需要留存的诊断应在窗口内转存并核对摘要。 本仓现有的 `mise run harness-maintain-checks` 同时执行报告和编译目录的维护。

## 查看命令帮助

用本次修订构建的 `chrono-host-bootstrap --help=zh-CN` 查看中文帮助，`--help` 查看英文帮助。旧版固定工具可能尚未提供该选项。遇到 `E_BOOTSTRAP_ORIGINAL` 时按[查询说明](../README.zh-CN.md#构建报告查询)核对 JSON 字段。遇到 `E_VERUS_COVERAGE` 时保留原始输出流，核对编译输入。

## 切换项目语言

要切换项目语言，在干净的工作区运行以下命令选择英文或简体中文。将生成文件和答案一起提交。

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

## 工作树自动维护

在主检出运行 `mise run harness-setup` 会安装[固定版本](maintenance-worker.toml)的维护程序，每两小时检查一次[本仓登记](cleanup.json)。关联工作树连续闲置六小时后，维护程序核对使用者并先保全源码。原分支保持不变。未解除保护的目录继续保留。需要恢复时按[工作树恢复说明](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理)读取回执中的原提交、暂存和工作区引用。

CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。停用已有服务请从主检出执行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。
