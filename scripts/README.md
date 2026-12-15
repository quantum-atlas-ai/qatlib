# Qatlib 开发与验证脚本


正式 Pages 使用 build_live_portal.py，仅构建页面模板和路由，动态读取固定 Metadata tag。DocGen、旧 API 快照和依赖图工具保留为独立可选工具，不属于任何正式发版门禁。

> 🌐 [English version](./README.en.md)

本目录包含在 [`lakefile.toml`](../lakefile.toml) 中注册的 Lean 维护与内核审计可执行工具，以及文档门户构建脚本：

- **`QatlibCache.lean`** · 在 Qatlib 仓库根目录执行 `lake exe cache get` 会先调用 Mathlib，再准备 Physlib 和 Qatlib 缓存，随后可用 `lake build` 构建全库。只需 Mathlib 时使用 `lake exe mathlib/cache get`。带参数的 Mathlib 请求直接传给原工具。缓存缺件仍可能触发源码编译。
- **`get_cache.lean`**（`lake exe get_cache`）：
  按 [`lake-cache.toml`](../lake-cache.toml) 自动拉取上游 `Mathlib`、`Physlib` 与 `Qatlib` 三层预编译构建缓存。
  `--plan`、`--only`、`--source` 的范围与失败处理见[首次构建指南](../docs/getting-started.md#first-build)。
- **`lint.lean`**（`lake lint` 或 `lake exe lint`，在 `lakefile.toml` 中配置为 `lintDriver = "lint"`）：
  只读静态源码、风格、导入、语义忠实度与文献引用检查器：
  1. **源码与风格检查**：校验标准 Apache-2.0 版权头、`Qatlib/` 允许的顶层目录（`Foundations`、`Concepts`、`Papers`）、严格的 `UpperCamelCase` 目录与文件名、全仓大小写不敏感路径零碰撞（`ERR_CASE`）、Unix `\n` 换行符、无行尾多余空白、分号前无空格，以及不含调试型 `set_option` 指令。
  2. **模块树与单向分层检查**：校验 `Qatlib.lean` 按字典序完整导入 `Qatlib/` 下所有模块、库内不使用顶层全量入口 `import Mathlib`（按需导入具体 `Mathlib.*` 子模块完全允许）、所有 `import Qatlib.*` 均指向真实源码文件，并静态强制单向分层依赖 `Foundations ← Concepts ← Papers`（反向依赖报告 `ERR_LAY`）。
- **`audit.lean`**（`lake exe audit`）：
  Lean 4 内核级 `.olean` 环境健全性与公理审计器。构建 `Qatlib` 后，将完整模块清单加载至 Lean 4 内核，并通过 `Lean.collectAxioms`（传递公理闭包）逐条验证全库所有 public/private 声明均为零 `sorry`（`0 sorryAx`）、未使用未经内核验证的计算规约（`Lean.ofReduceBool` / `native_decide`），且仅依赖 Lean 的三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）。CI 始终执行全量审计，不信任增量身份。
  历史 `verification/` 源码不是 Lake library 目标，公开论文入库也不再要求逐篇 consumer。
- **build_live_portal.py**：正式 GitHub Pages 入口。只核对固定 Metadata 发行配对及四个小索引，在 Git 路径清单上统计源码模块，生成双语轻量页面和稳定路由；每个 Paper/Unit 的数据由浏览器按需从公开 Metadata 读取。完整检查全部生成页面链接，不运行 Lean 或 DocGen。

  本地使用已验证发行回执：

      python3 scripts/build_live_portal.py --repo-root . --out-dir _site --pairing metadata-pairing.json

- **test_live_portal.py**：配对、路径库存、页面链接及浏览器数据入口的回归契约。
- **test_build_contracts.py**：Lean Build、编译产物缓存以及必需检查路由的独立回归；不依赖文档快照。

旧 build_site.py 的完整静态生成入口、build_docs.sh、docs_cache.py 与依赖图导出工具仅保留为可选独立工具，不进入正式 Pages、Build 或 Lint 门禁。生产门户不上传或读取 DocGen HTML 快照。
