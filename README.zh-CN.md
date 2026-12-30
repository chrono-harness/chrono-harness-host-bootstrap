# chrono-harness-host-bootstrap

[English](README.md) · [安装](.chrono-harness/USAGE.zh-CN.md) · [查询](#构建报告查询) · [编译](#核对编译输入) · [保留与恢复](#本地检查的保留窗口)

按配方准备宿主工具。

在仓库根目录按[安装说明](.chrono-harness/USAGE.zh-CN.md)运行 `mise run harness-setup`，为已选组织命令选取最新正式版。再运行 `mise exec -- ./check.sh` 建立检查所用链接，按变更验证工具绑定、Cargo 模块及其消费者。Rust 与 Verus 保持登记的版本配对。

## 迁移到 0.2.0

把 tool_bindings_registry 指向的登记改成下列格式。只列出支持的平台。安装选择 rust_toolchain 保留在构建配置中。

```json
{"schema":"chrono-bootstrap-toolchains/v2","platforms":{"Darwin/arm64":{"tools":{"cargo":"rustup","rustc":"rustup"}},"Linux/x86_64":{"tools":{"cargo":"rustup","rustc":"rustup"}}}}
```

直接声明以相同的 tools 对象作为 tool_bindings，保留 native_platform。删除旧摘要、路径约束和完整版本。升级时要同时切换读取器和声明。版本探测只记录本次观察。实际构建检验命令能力。同次替换或旧运行证据不匹配会使验证失败。继续用发行清单校验下载。

## 准备宿主

启动前先由宿主安装登记的 chrono-judge-registration（最初接入版本为 v0.1.0-alpha.1），并将其置于 PATH。初次构建、原始报告检查和证明构建都从固定或当前项目登记的原始字节调用 execution-methods；随后 bootstrap 选择 Rust 工具链并执行登记操作。

Bootstrap 向登记、FILEMAP 和 Runner 查询方法、闭包、编译器输出和单帧证据时，每次单独创建 [chrono-bulk](https://github.com/chrono-harness/chrono-harness-runner/tree/6987f8bd72036b7e46fa0acec9380b03c667067d/crates/bulk) 交换目录。处理大数据前请安装支持 `CHRONO_BULK_V1` 的接收端。小 JSON 走管道。单向正文达到 64 MiB 或超过该方向管道限额时，改传 80 字节回执。核对进程、通道、原件长度、身份和摘要后再解码。保留 64 MiB 项目原件、含换行的 128 MiB 单帧证据和单份 8 MiB 编译原件限制。其他协商正文上限为 256 MiB，调用方可提供更小上限。

`original-report-v1` 和 `validate-cargo-proof-originals` 可按原命令名协商，或继续直接使用标准输入输出。传输失败时保留原错，释放本次交换目录。请先排除故障，避免切换通道重试。

本仓发行在 Linux x86_64 和 macOS arm64 分别构建。安装或回退时从同一标签读取二进制和 SHA256SUMS，核对对应平台摘要。

启用生命周期所有者升级或原构建复用的宿主需要在 PATH 中安装提供 `adopted-owner-v1` 的 chrono-worktree。工作树程序核对属于它的部署状态。bootstrap 对返回的暂存记录和本仓构建报告、当前选中的可执行文件再做比对。普通首次构建以及独立的 Cargo-Verus 编译沿用各自登记的工具。

## 构建报告查询

从宿主根目录查询平台。该操作只读取信息。

```sh
printf '%s\n' '{"operation":"platform"}' | chrono-host-bootstrap original-report-v1
```

在宿主根目录运行 `chrono-host-bootstrap original-report-v1`。从 stdin 读一个 JSON 对象，成功时 stdout 输出 JSON 并退出 0，失败时 stderr 说明原因并退出 2。

| operation | 输入 | 返回值 |
| --- | --- | --- |
| `checkout` | 宿主相对路径 `profile` | 当前 Git 源和平台、原报告的完整 UTF-8 文本，以及校验后的安装目标、安装摘要和输出流描述 |
| `retained` | `profile`、`platform`、`source`、原文 `report`、保存输出流的绝对路径 `directory` | 用登记和两流原字节校验后的安装及流摘要。可传 `revision: {"commit":"…","tree":"…"}` 从固定 Git 树读取登记，该修订必须与报告的源一致 |
| `streams` | 原文 `report` | 按操作顺序列出 stdout、stderr 的路径、长度和 SHA-256。此操作仅解码描述 |
| `source` | 无 | 当前宿主的 commit、tree、dirty 和观察错误 |
| `platform` | 无 | 运行平台的 system 和 machine |

bootstrap 独立构建。两个 Cargo 项目从本仓和 crates.io 解析源码。运行宿主构建时，PATH 中的 `chrono-harness` 负责准入编译器输出、检查保留的进程证据和管理登记产物。原生子进程继承真实的 Unix 文件描述符。即使 bootstrap 提前退出，仍在工作的子进程继续持有相关租约。配置了 `.chrono-harness/logging.json` 的宿主通过已安装的 `chrono-diagnostics cli-events-v1` 写入滚动日志。

## 安装 CI 工具

宿主的 CI 已取得本版本的 `chrono-host-bootstrap` 并选定 mise 后，可从检出根运行 `chrono-host-bootstrap ci-link-tools-v1 MISE TOOL[=FIXED_ENV] ...`。工具按参数顺序发布至 `.chrono-harness/bin`。例如 `chrono-host-bootstrap ci-link-tools-v1 mise chrono-harness=CHRONO_CI_HARNESS_EXECUTABLE verus` 在 GitHub Actions 使用固定组件导出的 runner 路径，并从 mise 定位 Verus。其他环境从 mise 定位这两项。查无命令时先安装 `http:TOOL` 再查一次。设置 `GITHUB_PATH` 时，每个已链接命令的父目录逐行追加；命令失败时返回该次状态，保留此前已完成的链接。固定组件 Action 的版本要求和宿主切换见[迁移事项](https://github.com/chrono-harness/chrono-harness-host-bootstrap/issues/137)。

同一固定宿主二进制运行 `chrono-host-bootstrap ci-install-tools-v1 TOOL[=FIXED_ENV] ...` 时自行选择 mise。有可执行的 mise 则直接使用。本地缺少时提示安装并退出 1。GitHub Actions 缺少时按上述已登记平台下载固定版本并核对 SHA-256，链接完成或调用失败后回收临时安装目录。运行所需的组件名称与顺序来自宿主传入的参数。

组件的 `sh .chrono-harness/ci/install.sh` 可转发到 `ci-install-component-v1 REQUEST`。宿主 JSON 声明临时目录前缀 `stage_prefix`、相对检出的固定 `recipe`、有序 `tools`（含可选的 `工具=环境变量`）、对应的 `fixed_lines` 和命令诊断行 `lines`。在 GitHub Actions 中先暂存并刷新配方，使用已有 mise 或下载并核验它，再以 `mise -C` 逐项安装和绑定。普通检出使用当前目录。每成功链接一个工具后可向 `GITHUB_PATH` 追加其实际目录。宿主启动器通过 `CHRONO_PUBLIC_SH_ENTRY` 传递原入口名，错误沿用该命令的诊断、退出状态和已完成的文件操作。

### 在托管检查中复用 Rustup 归档

```sh
chrono-host-bootstrap ci-hosted-setup-v1 PACKAGE_REQUEST --rustup-archive-cache .chrono-harness/cache/rustup/
```

从检出根目录运行，提供检出内绝对路径 `RUSTUP_HOME`，并在 `.chrono-harness/cache/` 下独占一个归档目录。mise 配方声明完整 Rust 发行版本与 `profile = "minimal"`。该选项使用 Rust 官方分发服务器，支持原生 Linux x86-64 和 macOS arm64。mise 和 Rustup 使用传入的安装目录及本机目标。

安装前恢复归档目录。Bootstrap 读取 mise 选择，依据官方校验值核对发行清单，并按清单核对缓存归档。缺件或坏件重新下载，再交给现有 mise/Rustup 安装。Rustup 校验并消费私有下载目录的文件。归档目录中的文件以摘要命名，由宿主原有下载缓存保存。要绑定 Cargo 缓存身份，可以读取实际编译器及 Cargo 二进制和 `$(rustc --print sysroot)/lib/rustlib/` 内的安装原件 `multirust-channel-manifest.toml`、`multirust-config.toml`。

## 绑定 GitHub 模板

从 GitHub 模板创建的宿主在仓库根目录运行 `chrono-host-bootstrap prepare-template`。程序从声明的 GitHub origin 识别仓库，通过匹配的 Actions 事件或远端 HEAD 取得默认分支，并更新 `.chrono-harness/template-answers.yml` 的两个身份字段。源模板可以通过 `--template-repository OWNER/REPO` 传入其登记身份。在该源仓运行时，程序以当前检出的工作流目标设置答案和 PR 基线。所有平台注册的目标须相同。首次在派生仓本地设置时，程序遍历 `.chrono-harness/config.json` 直接登记或通过平台配置登记的工作流，将与模板原开发分支相同的 `target_branch` 绑定到派生仓默认分支。它保留宿主自选目标。曾绑定过本仓的检出沿用现有登记。设置在写入前读入全部适用工作流，写入失败时恢复本次已更新的绑定。选装 `chrono-pr` 时，从本仓 `pr-policy.json` 生成 `pr.json`。`required_checks` 登记共用检查。模板可用 `additional_required_checks_by_repository` 将完整仓库名映射到额外检查名称数组，例如 `{"owner/template":["Harness setup"]}`。初始化按 origin 匹配仓库名，保留共用检查的顺序并追加适用检查。选装 `chrono-instructions` 时，调用已安装的 `sync-rules`。在 GitHub Actions 中，初始化只生成当前作业使用的 PR 绑定，直接使用提交中的模板答案与规则。成功打印当前仓库和分支并退出 0，输入或命令出错时从 stderr 输出原因并退出 2。

## 核对编译输入

独立宿主先用 `chrono-host-bootstrap select-native-cargo-library <绝对 manifest 路径> <Cargo JSONL 原件>` 从本次 Cargo 构建 stdout 得到 dep-info 主名。Cargo 提供 UTF-8 JSON 和绝对产物路径。选择要求 `reason` 为 `compiler-artifact`、manifest 逐字相同、`target.kind` 恰为 `["lib"]`，且全部匹配记录合计只有一个 `.rmeta` 文件名。重复出现的同一路径也计入歧义。命令完整解码后才判定选择，成功时输出一行主名，读入、解码或选择失败时退出 1 并报告 `E_VERUS_COVERAGE`。主名保留原目录，去掉文件名开头的 `lib`（如果存在）和末尾的 `.rmeta`。

独立宿主可用 `chrono-host-bootstrap check-compiler-sources native <dep-info 主名> <声明源>...` 核对原生 Rust 编译依赖。它读取同名 `.d` 并检查每一条声明源。Verus 的 `check-compiler-sources proof <输出库> <声明源>...` 读取库附带的 `.d`，核对输出目标和全部声明源的实际路径、长度及 SHA-256。两种调用均通过宿主 PATH 中的 `chrono-harness compiler-output-v1` 解析原件，拒绝时报告 `E_VERUS_COVERAGE`。 同源判定从完整参数中取得模式、输出和原有序源列表。native 读取的标准 Path 比较、普通文件类型与 canonicalize 结果为 OS 接口：同一路径直接核声明源；路径不同则要求头部指向普通文件且解析后与所选 .d 相同。proof 按编译器原顺序核对全部声明源的路径、长度与摘要。

### 收取独立的 Verus 证明

需要在全部编译调用结束后收取证明结果的宿主，为每个登记操作保留本次的独立报告和输出库，并运行 `chrono-host-bootstrap check-compiler-proof <Verus 版本> <commit> <原 stdout JSON> <输出库> <声明源>...`。程序要求库是非空普通文件，通过 runner 的 `proof-rows` 核对上报的版本、commit 和整根结果，再给 `dependency-matches` 核对目标、路径、字节数和 SHA-256。成功时返回原报告字节；缺原件或有一项不合格时报 `E_VERUS_COVERAGE`。宿主从该次专属输出目录分别收取每个必需操作。

需要把证明报告归到具体操作时，在仓库根目录创建本次专属的临时目录，依次运行：

```sh
chrono-host-bootstrap run-compiler-proof "$scratch" "$operation" "$verus" "$root"
chrono-host-bootstrap collect-compiler-proof "$scratch" "$operation" "$verus" "$version" "$commit" "$root" "${additional_sources[@]}"
```

第一条命令使用宿主指定的 Verus，创建独占的操作目录并保存其进程原件、输出库和 dep-info 摘要。第二条命令按登记的操作、根、可执行文件、原始命令行与本轮原件逐项收取，成功时输出原报告字节；缺少或错配时返回 `E_VERUS_COVERAGE`。宿主负责该临时目录的写入隔离与回收，以及 Verus 的选择、校验和安装。判断依赖进程、编译器、文件系统与摘要算法的实际行为。

原生 Rust 检查通过已安装 runner 的 `compiler-output-v1 dependency-header` 读取 rustc 当时写下的目标主名。复用 Cargo 缓存时，目录别名和包含 `..` 的路径须实际解析到本次选中库的同一个普通 dep-info 文件；另一个目录中的硬链接和指向该文件的符号链接会被拒绝。

### 收取 Cargo 证明

当普通构建与证明使用同一组包依赖时，在仓库内的 Cargo workspace 登记包、库及库类型的 `[[example]]` 目标，提交同一份 `Cargo.lock`。需要验证的包由宿主选择。例如已有 `identifiers`、`verifier` 两个包的宿主可运行以下命令。

```sh
chrono-host-bootstrap run-cargo-proofs "$scratch" verify-packages "$cargo_verus" crates/proofs/Cargo.toml identifiers verifier
chrono-host-bootstrap collect-cargo-proof "$scratch" verify-packages "$cargo_verus" crates/proofs/Cargo.toml verifier "$version" "$commit" crates/proofs/verifier/Cargo.toml crates/proofs/verifier/src/lib.rs
```

需要按文件登记并在 scratch 回收后复核的宿主，收取该根时使用相同参数的 `collect-cargo-proof-original`。它在标准输出发布当前 Cargo 回执引用、目标、库身份、原 dep-info 和该根 Verus 报告的 SHA-256。宿主按引用保留同一次编译的回执和原 stdout，多个根共享一份。用 `validate-cargo-proof-originals` 从标准输入提交回执、原 stdout、版本、commit 以及每根固定候选源的长度与 SHA-256。程序核原编译命令和串行 Cargo 目标，逐根核对整根报告与编译输入，成功输出根路径到原报告 SHA-256 的映射；来源不符时非零退出。

从宿主根目录调用。传入已存在的本次临时目录、Verus 分发中的 `cargo-verus` 以及 workspace 根 manifest。执行器用 Cargo metadata 获取所选包的目标，用该 workspace 的锁文件在新 target 目录串行编译。宿主为每个必需的根收取一次结果，需要绑定的其他源可接在根路径后。收取成功返回该根的原始 Verus JSON。调用、根、原始流、库、验证元数据或编译器记录的输入与本轮不符时，命令以退出码 1 报告 `E_VERUS_COVERAGE`。

`.d` 给出 rustc 记录的源和二进制依赖及其校验值。`.rmeta`、`.vir` 和 `.rlib` 均核对产生时的内容。库目标的 `.rlib` 在本步骤是构建产物；最终程序是否链接它需要在最终链接步骤查验。原始 stdout、stderr、收据与 Cargo target 均在调用者的临时目录中，收取结束后随该次工作清理。

## 本地检查的保留窗口

本仓的本地完整检查在 `.chrono-harness/state/collection/check.json` 发布报告。需要保留的结果应在 24 小时内将报告及其引用的原件转存至检出外，并从接收位置读回。各 Verus 操作的编译库和依赖文件由项目判官读取，成功后由当前操作释放。

运行 `mise run harness-maintain-checks` 可执行一轮本仓的检查产物维护。已到期的成功报告在读取和交付义务结束后释放，后续维护轮次回收失去引用的原件。没有业务事件或显式维护时，到期的文件会继续占用磁盘。

## 原生检查的临时编译目录

从宿主仓库根运行 `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]`。程序从环境变量 `CHRONO_NATIVE_SCRATCH` 读取专属的绝对目录，路径位于 `target/native-checks/`。成功退出时释放本次目录；失败时保留到宿主设定的窗口。标准错误在启动子程序前给出目录，需长期留存的数据请在窗口内转存。外部自选的 Cargo target 仍由调用方管理。

组件的 `./check.sh --native` 使用 `temporary` 配方时，在 `.chrono-harness/state/native-check` 或 `.chrono-harness/native-check` 下为本次检查分配一个 `check-` 目录。每个目录共用一个归属标记和一把使用锁。正常结束且没有读者时立即回收。失败时保留原退出状态并刷新保留时间。下次分配前，按整个目录内最近的修改时间保留 24 小时。仍需诊断的原件须在窗口内转存。

自动维护先独占根目录 `/` 的文件锁。父进程已取得同一锁时，通过 `CHRONO_PROCESS_FDS` 传递该描述符，按顺序执行各子操作。维护仅处理有完整归属标记、Git 未跟踪且能独占的目录。空闲时间必须达到 21600 秒和宿主保留期两者中较长的一项。目录内覆写会重置窗口。程序不跟随链接，不保留逐文件清单，不接管没有完整标记的旧目录。

将 `chrono-host-bootstrap native-scratch maintain 86400` 登记为宿主的维护操作，可在最后写入或失败满 24 小时且最后一个持锁进程结束后清理。参数是正整数，以秒为单位。工具核对 Git 索引和 HEAD，保留跟踪路径，以及身份不符的目录。下一次成功处理该目录的维护轮次会回收符合条件的材料。

发行文件 `chrono-native-maintain-<platform>` 供 runner 的旧工作树在未安装工具的定时环境内直接启动。它接受原维护入口的保留秒数，调用与 `native-scratch maintain-legacy` 相同的旧目录维护实现。宿主在调用这一步成功后，再用已有的分配器链接维护新格式目录。

## 产品规范

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list host-bootstrap` 浏览本仓条款。[本产品规范](spec/catalog.zh-CN.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)
