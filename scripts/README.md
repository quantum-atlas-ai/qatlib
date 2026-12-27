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

## 查找声明并核对完整的 Lean 类型

在主库的数学发版标签下运行。变量 `metadata` 指向同号标签的
[Metadata 仓库](https://github.com/quantum-atlas-ai/qatlib-metadata)根目录，`tmp` 指向临时目录。
检索脚本只用 Python 标准库。

~~~bash
cards="$tmp/cards.sqlite"
python3 -B scripts/staging_call_card.py export --staging-root . \
  --metadata-root "$metadata" --expected-commit "$(git rev-parse HEAD)" \
  --strict-pin --out "$cards"
~~~

先看导出摘要中的 `index_code` 和 `index_kind`。配对一致的对象索引（`objects`）包含定义和源码行号。
附加索引缺失或对应旧版时，`theorems` 从本次配对的 v4 数据读取 Foundations 和 Concepts 的定理，
核对分片摘要，按编译记录返回实际模块和完整类型。缺少行号时留空。跳过的对象索引版本会列在
`ignored_object_index_code` 中。

使用 Metadata 工作树时，`--strict-pin` 要求 `metadata/` 内受 Git 跟踪的文件没有改动。
直接使用解压包时，需另行核实来源。只核对清单版本和分片摘要，识别不了从其他版本整组复制的索引。

本地改动后运行 `update`，它从导出时的源码提交开始比较，能跟踪移动、已提交的改动和撤销。
等价源码在本地使用另一提交号时，可在导出时用 `--base-ref` 指定。摘要中 `source_match` 为
`explicit-mapping` 表示当前仓没有对应的公开提交，等价性需调用者另行核实。更换基线或升级旧索引时重新导出。
命令行对完整的点分名称、`#check 名称` 和 `--exact` 查询只返回完全匹配的声明。论文层声明请到论文库检索。
验证 Lean 需要预先编好依赖，并为调用文件选用新文件名。

~~~bash
python3 -B scripts/staging_call_card.py update --staging-root . --db "$cards"
python3 -B scripts/staging_call_card.py query --db "$cards" --limit 3 \
  --lean-check "$tmp/Check.lean" "expected cost of copies at stopping time"
lake --no-build lean "$tmp/Check.lean"
~~~

标为 `OVERLAY-SOURCE-PREVIEW` 的条目从源码抽取，签名可能省去段落变量。查询会为返回的名字生成一个 Lean 文件。
最后一条命令读取完整类型，核对每个声明的归属模块和传递公理。确认进程成功退出且每个结果都有一行
`RESOLVED`，再对照所需的前提和结论。也可试搜「霍夫丁样本量」或「估计期望 副本数 查询次数 门数预算」。

## 论文库与勘误

[论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html) 按来源仓和论文 ID 区分记录。同篇论文在不同仓的原文版次、声明、证明范围和勘误各自保留。[依赖与编译](https://quantum-atlas-ai.github.io/qatlib/papers.html?tab=build) 展示实际 Lake 锁和指定运行的缓存数据。文献引用不会增加 Lake 依赖。阅读论文只请求固定提交的 JSON，构建命令由读者在对应仓库手动运行。

[勘误](https://quantum-atlas-ai.github.io/qatlib/papers.html?tab=errata) 由论文所有者维护。主库数据写在 `qatlib-metadata`，领域论文写在各自仓库。用该仓的 v4 校验和生成流程更新 `metadata/papers/<PaperId>.json` 的 `errata`，保留原有 `eNNN` 键、版次、原文定位、证据地址、核查依据和受影响的声明。已证实的传播、原文修正与 Lean 证据分字段登记。`confirmed`、`documented` 和 `no_defect` 分别对应已确认、仅记录和核查无误。证明缺口、未核实的反馈和编译失败都不自动算作原文错误。详情页的反馈链接在论文所属仓预填 Issue，提交前请核对原文。

### 版本索引如何更新

[模块树](https://quantum-atlas-ai.github.io/qatlib/units.html)按共享层、主题、单元和模块路径展开。输入完整 Lean 名称可按需读取对应声明分片。在[论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html)选择仓、论文、定理或勘误。Quantum Algorithm Zoo 分组采用已核对的文献清册。新增原文或版次变化时，先归入待核。

每个领域仓独立发布 `vYYYY.M.N` 正式标签。Pages 每小时第 17 分钟、部署时及手动刷新时，按数字比较各仓的正式标签并解析到精确提交。页面显示该仓实际使用的 Qatlib 与 Metadata 配对。遇到标签移动或新版本数据无效时更新失败，已部署页面保持可用。定时检查若没有新版本，直接跳过部署。

新仓在 `scripts/site/paper-sources.json` 登记中英文名称和首个受测快照。离线检查需 Python 3.11 或更新版本、已取回标签的本地检出及该仓使用的 Qatlib 配对回执。刷新主库时用 `--refresh-source Qatlib`，指定包含配对提交的 Metadata 检出。

```sh
python3 scripts/build_live_portal.py --refresh-source QatlibQuantumCircuits \
  --checkout ../QatlibQuantumCircuits --tag v2026.12.1 --pairing metadata-pairing.json
python3 scripts/test_live_portal.py
python3 scripts/test_refresh_paper_sources.py
```

### 论文移交与旧链接

[移交目录](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=Qatlib&group=domain)按接收仓的正式标签读取论文。旧版的目录、短链接和中英文地址会转到目标论文，并按需要转换声明、定理和勘误锚点。阅读名称相同的结果时，核对来源仓和标签。详情页的原始记录链接保留移交前的证明范围和勘误，跨库引用可直接跳到提供证明的论文。

在 `scripts/site/paper-transfers.json` 记录源 Paper ID、接收仓、目标 ID、固定原件和历史记录的摘要，以及变更的锚点。移交前保留主库原有入口。移交发布时先更新接收仓标签，再更新主库配对。Pages 会检查目标记录、历史记录与勘误键，验证通过后统一切换。使用 `site-release.json` 中的 `paperTransfers` 核对已生效的移交数。
