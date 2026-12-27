# 快速开始与缓存指南

> 🌐 [English version](./getting-started.en.md)

本文档介绍如何安装 Lean 4 工具链、将 `Qatlib` 作为下游依赖引入、在本地拉取三层预编译缓存进行增量开发，以及排查常见的构建与编辑器问题。

## 1. 环境准备

1. **安装 `elan`（Lean 4 版本管理器）**：
   参考 [Lean 4 官方快速开始](https://lean-lang.org/lean4/doc/quickstart.html) 安装 `elan`。进入仓库目录时，`elan` 会自动根据 [`lean-toolchain`](../lean-toolchain) 下载并切换到对应的工具链版本（`leanprover/lean4:v4.35.0`）。
2. **推荐硬件配置**：
   - 若使用 `lake exe get_cache` 拉取预编译缓存：建议预留 **15 GB** 以上磁盘空间与 **8 GB+** 内存；
   - 若不使用缓存从零全量编译：建议 **16 GB+** 内存与多核 CPU。

## 2. 作为下游依赖使用

从[发行版](https://github.com/quantum-atlas-ai/qatlib/releases)选择快照，并将该版本的 [`lean-toolchain`](../lean-toolchain) 复制到你的项目。以下 `lakefile.toml` 示例使用 `leanprover/lean4:v4.35.0`。如需领域仓的证明，请先核对[各仓锁定的 Qatlib 版本](https://quantum-atlas-ai.github.io/qatlib/papers.html?tab=build)。

```toml
[[require]]
name = "Qatlib"
git = "https://github.com/quantum-atlas-ai/qatlib.git"
rev = "v2026.12.16"
```

首次添加依赖时，在下游项目运行 `lake update Qatlib`，提交 `lake-manifest.json`。主动升级依赖后，再按新版本准备构件。克隆 Qatlib 本仓时已包含锁文件。

在下游项目里，用 `lake exe Qatlib/get_cache` 选择 Qatlib 的缓存工具。在 Qatlib 本仓根目录可简写为 `lake exe get_cache`。

### <a id="first-build"></a>按需要选择首次构建范围

在 Qatlib 仓库根目录执行 `lake exe cache get` 会先调用 Mathlib，再准备 Physlib 和 Qatlib 缓存，随后可用 `lake build` 构建全库。只需 Mathlib 时使用 `lake exe mathlib/cache get`。带参数的 Mathlib 请求直接传给原工具。缓存缺件仍可能触发源码编译。

从具体定理所在模块开始。第一条命令解析 Lean 导入并报告数量。每个 Mathlib 入口还会引入自己的传递依赖。第二条命令准备目标依赖，交给 Lake 核验。

```bash
lake exe Qatlib/get_cache --plan Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
lake exe Qatlib/get_cache --only Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
```

```lean
import Qatlib.Papers.GroverSearch96.MainResults.GainConvergence

#check Qatlib.Papers.GroverSearch96.MainResults.gain_formula
```

多个完整模块名可以用空格分隔。Lake 首次运行可能先安装锁定的软件包、编译缓存客户端。按需模式只向 Mathlib 请求对应入口，仅在需要 Physlib 时载入其映射。参数过长时会取完整 Mathlib 缓存。Qatlib 映射按当前提交或相同源码树获取，Lake 按实际依赖哈希选择构件。缺件时 `--only` 返回失败，不会转入 Qatlib 源码编译。请检查网络和依赖版本后重试。缓存检查不提供证明审计结论。

如果目标很小，下载清单和登记缓存的时间可能超过实际编译时间。计划只包含少量 Qatlib 模块、没有外部依赖时，可优先使用 `--source`。

若要验证从头编译，请另用干净的克隆和同一份锁文件，按范围选用下面一条命令。两条命令均准备上游缓存，忽略 Qatlib 构件映射，保留本地已完成的构建记录。独立计时应使用全新工作树。中断后在原工作树重试可复用进度。

```bash
lake exe get_cache --source Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
```

下一条命令会编译整个 Qatlib。只有需要全库时才运行。若还要测量全部上游源码编译，请使用无依赖构建产物、空缓存的全新工作树，在 POSIX 终端运行 `LAKE_ARTIFACT_CACHE=false lake --no-cache build Qatlib`。这会连同 Mathlib 和 Physlib 一起编译，可能耗时更久。

```bash
lake exe get_cache --source Qatlib
```

内存有限时可在 POSIX 命令前加 `LEAN_NUM_THREADS=2`，PowerShell 使用 `$env:LEAN_NUM_THREADS = "2"`。遇到内存压力先降到 1。工作树与缓存尽量放在本机高速磁盘。失败后保留已有产物，解压依赖期间避免同时启动第二次构建。准备好依赖后，日常修改用 `lake build +Qatlib.Papers.GroverSearch96.MainResults.GainConvergence`。聚合导入和全库审计会遍历全库。

## 3. 本地开发、三层缓存与按需构建

### 3.1 克隆仓库并拉取缓存

```bash
git clone https://github.com/quantum-atlas-ai/qatlib.git
cd qatlib

# 拉取三层预编译缓存
lake exe get_cache
```

`lake exe get_cache`（源码见 [`scripts/get_cache.lean`](../scripts/get_cache.lean)）会自动按顺序执行三步：
1. Mathlib 客户端先还原所需的上游依赖。查询下界使用的 `Archive.Sensitivity` 从 Mathlib 包目录解压，产物留在所属包内，依赖仍按项目锁定的版本解析。
2. **Physlib** 按锁定工具链读取该包配置的缓存服务与作用域。
3. **Qatlib** 登记映射并下载可用归档。Lake 在构建时按需展开构件。

无参数命令仍会在缓存缺失时继续。紧接着运行 `lake build Qatlib` 可能编译所有缺件。若要避免意外重编，请使用带目标的 `--only`，或对已准备的全库执行 `lake --no-build build Qatlib`。

### 3.2 按需构建与统一静态审计

拉取缓存后，`lake build` 只会增量编译你修改过的文件及其下游依赖：

```bash
# 编译单个模块（推荐日常开发使用）
lake build Qatlib.Foundations.Information.Channels.ChannelTheory.ChoiKraus
lake build Qatlib.Papers.GroverSearch96.MainResults.GainConvergence

# 编译全库
lake build Qatlib

# 运行秒级代码风格与模块导入检查（不加载编译环境）
lake lint

# 运行内核级零 sorryAx 与标准公理集验证（加载已编译的 .olean 环境）
lake exe audit
```

## 4. VS Code 编辑器配置与常见问题排查

1. **必须打开仓库根目录**：
   在 VS Code 中安装官方 [Lean 4 扩展](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) 后，请务必通过 **File → Open Folder** 打开 `qatlib` **根目录**（不要单独打开 `Qatlib/Papers` 等子目录，否则 Lake 无法读取根目录的 `lakefile.toml` 与 `lean-toolchain`）。
2. **编辑器内符号跳转与悬停提示**：
   运行 `lake exe get_cache` 将预编译构件拉入本地 Lake 缓存后，VS Code 的 `lean --server` 可直接复用预编译的 `.olean` 与 `.ilean` 索引，无需等待漫长的后台重编即可获得完整的类型提示与跳转支持。
3. **常见缓存问题排查与缓存未命中说明**：
   - **缓存未命中时会发生什么**：若你在本地修改了上游源码、锁定了尚无预编译构件的自定义分支，或 `Physlib` / `Qatlib` 远端缓存暂未覆盖某个历史提交，Lake 会自动退回到本地从源码编译缺失的模块（首次无缓存编译 `Physlib` + `Qatlib` 视 CPU 核数可能需要数十分钟至数小时，建议确保 **16 GB+** 可用内存）。
   - 若切换分支或更新依赖后出现 `.olean` 版本不匹配报错，可先执行 `lake exe get_cache` 重新同步；
   - 若本地构建目录状态异常，可执行 `lake clean` 清理本地构建产物后再运行 `lake exe get_cache && lake build`。
