# Qatlib 开发与验证脚本

> 🌐 [English version](./README.en.md)

本目录包含在 [`lakefile.toml`](../lakefile.toml) 中注册的 Lean 维护与内核审计可执行工具，以及文档门户构建脚本：

- **`get_cache.lean`**（`lake exe get_cache`）：
  按 [`lake-cache.toml`](../lake-cache.toml) 自动拉取上游 `Mathlib`、`Physlib` 与 `Qatlib` 三层预编译构建缓存。
- **`lint.lean`**（`lake lint` 或 `lake exe lint`，在 `lakefile.toml` 中配置为 `lintDriver = "lint"`）：
  只读静态源码、风格、导入、语义忠实度与文献引用检查器：
  1. **源码与风格检查**：校验标准 Apache-2.0 版权头、`Qatlib/` 允许的顶层目录（`Foundations`、`Concepts`、`Papers`）、严格的 `UpperCamelCase` 目录与文件名、全仓大小写不敏感路径零碰撞（`ERR_CASE`）、Unix `\n` 换行符、无行尾多余空白、分号前无空格，以及不含调试型 `set_option` 指令。
  2. **模块树与单向分层检查**：校验 `Qatlib.lean` 按字典序完整导入 `Qatlib/` 下所有模块、库内不使用顶层全量入口 `import Mathlib`（按需导入具体 `Mathlib.*` 子模块完全允许）、所有 `import Qatlib.*` 均指向真实源码文件，并静态强制单向分层依赖 `Foundations ← Concepts ← Papers`（反向依赖报告 `ERR_LAY`）。
- **`test.lean`**（`lake test` 或 `lake exe test`，在 `lakefile.toml` 中配置为 `testDriver = "test"`）：
  Lean 4 内核级 `.olean` 环境健全性与公理审计器。将编译后的 `Qatlib` 环境加载至 Lean 4 内核，并通过 `Lean.collectAxioms`（传递公理闭包）逐条验证全库所有声明均为零 `sorry`（`0 sorryAx`）、未使用未经内核验证的计算规约（`Lean.ofReduceBool` / `native_decide`），且仅依赖 Lean 的三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）。
- **`build_site.py`**（`python3 scripts/build_site.py`）：
  纯 Python 静态文档门户生成脚本，将中英文指南、全库模块导览、文献索引（`docs/references.bib`）与 `doc-gen4` API 参考文档组装为统一的 GitHub Pages 站点（工作流见 [`.github/workflows/docs.yml`](../.github/workflows/docs.yml)）。
  `/` 直接呈现中文，`/en/` 呈现英文，两者共用 `/assets/` 和 `/docs/`。旧 `/zh/` 地址跳转到对应的中文页面。用 `--site-url` 设置规范链接、分享卡片、站点地图和 `llms.txt` 的公共基址。
  界面文案存放在 `scripts/site/locales/zh-Hans.json` 与 `scripts/site/locales/en.json`，两份文件的键和占位符须对应。双语指南从 Markdown 渲染。组装 API 参考文档时，使用 `--mathjax-dir` 提供 MathJax 3.2.2 的 `es5` 目录。声明索引在输入搜索词或展开关联声明列表时加载，原始 doc-gen4 文档快照可继续复用。
  中英文书目页 `papers.html`、`en/papers.html` 提供公开论文目录和引用文献。概念关系来自已编译定理类型或证明中的直接引用，每条关系可进入一对 API 声明。发行构建还链接至受测 Git 提交的源码。关闭 JavaScript 后仍可阅读静态条目及详情。

  Docs 工作流从目标提交组装目录、指南、变更记录、API 和已入库的公开贡献 skill。`site-release.json` 记录提交、Lean 工具链、双语读者 HTML 和定理图摘要，`assets/paper-index.json` 保存论文条目和证据。验证指定提交时，在通常的 `--docgen-dir`、`--mathjax-dir` 参数后加入 `--revision "$(git rev-parse HEAD)" --source-repository OWNER/REPO`。本地预览可省略 `--revision`。

- **`build_dependency_graph.py` / `export_theorem_dependencies.lean`**（`python3 scripts/build_dependency_graph.py --output-dir .`）：
  从编译后的 Lean 模块部件中提取公开定理类型与证明项的直接引用，并打包为 `theorem-dependencies.json.gz`，随 API 参考文档一并发布，供定理依赖星图按需加载。前端资源位于 `scripts/site/`。使用单独生成的数据预览时，可向 `build_site.py` 传入 `--dependency-graph <文件>`。
  跨模块同名的定理常量会触发警告，星图省略对应节点及关联边，API 页面也省略这些节点的星图链接。
- **`test_dependency_graph.py`**（`python3 scripts/test_dependency_graph.py`）：
  使用仓库指定的 Lean 工具链验证定理提取，并通过 Node.js 测试星点点击范围、跨层级导航和 API 文档链接。CI 使用 Node.js 22，无需安装 npm 依赖。本地未安装 Node.js 时仍可正常运行 Lean 提取测试。
- **`docs_cache.py` / `build_docs.sh`**：
  自维护的文档快照协议，使用 R2 存储，独立于 Lake 编译缓存；不是 `doc-gen4` 的稳定公共接口。HTML 按源码与渲染输入指纹精确复用，分析快照按 Lean 工具链、依赖锁和协议标识兼容复用。门户说明变更可直接复用原始 HTML。

  未命中精确 HTML 时，托管与自托管 Runner 都恢复兼容的分析快照，并按当前源码增量生成 HTML。Lean 编译缓存依次尝试相同输入、当前提交和最近 25 个祖先提交；Lake 校验依赖哈希并补编缺失或过期模块。缺少 `LAKE_CACHE_KEY` 仅跳过 R2 快照上传，不阻止生成、门户校验或 Pages 部署；Pages 是否部署仍由工作流设置控制。`CHANGELOG.md` 变动会触发门户更新。纯文档 PR 通过轻量变更分类返回 `Build and kernel audit` 成功结果；改变 Lean、依赖或构建工具时仍须完成编译与内核审计。

  对象位于 `docs/quantum-atlas-ai/qatlib/tc/<toolchain>/`：

  ```text
  objects/<sha256>.tar.gz
  html/<fingerprint>/current.json
  analysis/<compatible>/current.json
  ```

  每份 JSON 只记录协议标识、输入指纹、兼容键和归档 SHA-256。归档按路径排序，固定 tar/gzip 时间为零、uid/gid 为零、用户名与组名为空，并统一文件权限。发布者须串行运行：先上传归档并回读校验，再更新 JSON；读取者在替换本地产物前校验兼容性、校验和与内容。两次写入之间发生中断时，旧清单仍指向完整归档。SQLite backup 保存已提交的 WAL 内容，并与分析标记一起归档。没有 current 清单时，读取器仍可恢复旧的直存归档和更早的按摘要存储的分析文件。

  `DOCGEN_SRC=github` 和规范的 Git remote 决定源码仓库地址。锁定的 `doc-gen4` v4.35 仍将链接固定到构建提交，无法通过环境变量指定分支，因此渲染 HTML 前将 Qatlib 的 `source_url` 统一为公开仓库的 `main` 链接，无上传凭据时也执行。恢复、裁剪和发布前，`assert_analysis_schema` 集中检查 `modules(name TEXT PRIMARY KEY, source_url TEXT)` 及依赖行的级联删除约定；不符合时给出明确升级提示。其余表与序列化数据仍交由 `doc-gen4` 自身校验。

  打包分析快照时，`.doc.trace` 及引用预处理的 `.trace` JSON 副本只保留 `schemaVersion` 和 `depHash`。Lake v4.35 对这些标记文件的命中检查使用依赖哈希与文件是否存在，`inputs` 和 `log` 缺省为空，`outputs` 缺省为空值；因此移除依赖路径说明与日志不会改变命中结果。本地 trace 保持原样；归档中的数据库、标记与 HTML 仍须全部通过严格的发布内容检查。

  升级 Lean 或 `doc-gen4` 时，核对 `lakefile.lean` 的 `srcUri.github`、`DocGen4/DB/Schema.lean`、`Lake/Build/Common.lean` 的 `BuildMetadata` 解析与标记命中检查、`.doc`/渲染标记约定及本脚本的 schema 断言；运行 `python3 scripts/test_docs_pipeline.py`，验证冷启动、增量恢复、已删除模块清理和最终源码链接。若协议语义不再兼容，更新 `FORMAT` 并重建分析；仅迁移存储布局或移除 trace 诊断字段时保留兼容键，以便接续已有分析成果。


维护者可从 Staging main 手动预热已公开版本的 API 与分析快照。在 `replay_release` 填写 Public main 历史中的完整提交，并启用 `publish_replay_cache`。普通预演默认只读；站点部署走后续正式工作流。
