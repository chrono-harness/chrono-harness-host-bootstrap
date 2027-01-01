# chrono-harness-host-bootstrap 使用说明

[English](USAGE.md) · [产品指南](../README.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

按配方准备宿主工具。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

## 安装工具与选择版本

首次检出运行 `mise trust` 和 `mise run harness-setup`。普通安装为已选组织命令解析最新公开正式版。[启动脚本](install-tools.sh)运行仓内 Distribution 安装器，使用[请求](installer/request.json)中固定的 Host Release 解析器。安装器核实实际文件，把版本与平台摘要写入 `.chrono-harness/state/tool-selection/versions.toml`。用 `mise which chrono-host-bootstrap` 查看选中路径。Rust 与 Verus 按 [mise 配方](../.config/mise/conf.d/chrono-harness.toml)配对。

在[模板答案](template-answers.yml)中用 `tool_versions` 单独指定版本，并同步安装请求。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`，也可将 `preview` 换成 `stable` 或精确的 `v` 标签。选版在新收据发布前失败时，旧收据继续生效。修正输入后再运行普通安装即可恢复本仓选择。各分支、标签和 detached HEAD 规则相同。

本仓请求设为 `bind_registered: false`。关联树的 setup 为 mise 选择命令。运行 `mise exec -- ./check.sh` 时，入口先用 `sh .chrono-harness/ci/install.sh` 校验相邻的 Host Bootstrap 0.1.26 引导程序，通过 `ci-install-tools-v1` 在调用目录的 `.chrono-harness/bin/` 下建立或更新 15 个链接，再启动 Runner。其他宿主可用安装脚本的绝对路径。本地需要 mise。带参数的 `./check.sh` 由引导程序读取[原生检查配方](ci/native-check.json)。主检出安装维护服务时也会准备链接。

GitHub Actions 用[单独固定的 Host Bootstrap Action](ci/fixed-components/action.yml) 运行 `ci-install-tools-v1`，组件映射和顺序见 [units.json](ci/units.json)。CI 在缺少 mise 时可下载并校验。Dependabot 单独提交 Action 更新。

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

安装或升级工具后，在主检出运行 `mise run harness-bind-scratch`。它核对所选 Host Bootstrap 的平台摘要，记录绝对路径。已有服务集中管理多个仓库时，绑定前用 `CHRONO_WORKTREE_TIMER=off mise run harness-setup` 安装工具。[worktree.json](worktree.json) 变更后，刷新集中服务的登记范围。

对已交接且持有租约的工作树，[维护脚本](maintain-linked.sh) 依据主检出选版再次核对程序，在目标内运行 `native-scratch maintain 86400`。查看工作器回执的 `linked_scratch_maintenance` 字段了解结果。缺失或失效的绑定会保留暂存，此时可在主检出重新安装并绑定。失败检查在最后一次写入后至少保留 24 小时。此操作不处理报告和源码。

在主检出运行 `mise run harness-setup` 会安装[固定版本](maintenance-worker.toml)的维护程序，每两小时检查一次[本仓登记](cleanup.json)。关联工作树连续闲置六小时后，维护程序核对使用者并先保全源码。原分支保持不变。未解除保护的目录继续保留。需要恢复时按[工作树恢复说明](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理)读取回执中的原提交、暂存和工作区引用。

CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。停用已有服务请从主检出执行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。
