# 贡献指南

> 🌐 [English version](./CONTRIBUTING.en.md)

欢迎通过 Issue 与 Pull Request 参与 `Qatlib` 的开发与完善。如计划新增较大规模的模块或重构已有基础定义，建议先开 Issue 讨论设计方案。

## 开发环境准备

1. 安装 [Lean 4 (`elan`)](https://lean-lang.org/lean4/doc/quickstart.html)。
2. 克隆仓库并拉取依赖缓存：

```bash
git clone https://github.com/quantum-atlas-ai/qatlib.git
cd qatlib

# 拉取上游 Mathlib / Physlib 及 Qatlib 预编译缓存（推荐）
lake exe get_cache
```

3. 构建你所修改的模块：

```bash
lake build Qatlib.Foundations.Information.Channels.ChannelTheory.ChoiKraus
```

## 维护者如何集成与发布

在独立的私有预发仓，维护者可把内部改动直接快进推送到 `main`，也可直接合入内部 PR，无需先等预发 PR 的 CI。公开仓的 `main` 仍通过受保护的 PR 更新，外部贡献继续走审阅流程。

调试时先检查受影响的模块和调用方，复用已验证的构建产物。可以把连续修复合在一次推送中。预发主线出现失败时，在后续提交中修复，保留上一个可用版本。

准备发行时，固定一个提交及其 Git 文件树，集中完成适用的构建、lint、公理审计、数据与缓存检查。仅通过验收的同一棵文件树可进入公开发布流程。调试缓存与正式签名产物分开管理。候选内容改变时，重新验证受影响的结果。

## 维护者候选缓存验证

如需为尚未合入 `main` 的 `next/*` 分支生成精确缓存，请在 `main` 上手动运行 `Build` workflow，并同时填写 `candidate_ref` 与 40 位十六进制的 `candidate_sha`。Build 会使用 `main` 上的 workflow 代码，校验同仓分支与 SHA 对齐后 checkout 该精确提交，并完整执行现有编译与 `lake exe audit` 审计。

Cache workflow 只接受同仓 `main` 上成功的 Build run。发布前会校验 producer workflow SHA、真实 target SHA/tree、input-tree digest 与 outputs digest；缺少 `LAKE_CACHE_KEY` 时严格失败。三个映射对象均执行 PUT 后 GET 并逐字节比较。

<a id="paper-intake"></a>

## 贡献论文证明

可以用 arXiv 编号、DOI 或题名指定论文，也可以从随包候选池抽选。[论文入库技能](.agents/skills/qatlib-public-paper-intake/SKILL.md) 给出了公开查重、固定原文版本、在公开 `Qatlib` 模块树中编写 Lean 定理、准备外部 Metadata proposal，以及从个人 fork 向 `quantum-atlas-ai/qatlib` 的 `main` 提交 PR 的流程。

```sh
skill=.agents/skills/qatlib-public-paper-intake
python3 "$skill/scripts/choose_paper.py" --metadata-root ../qatlib-metadata-paired --paper 'quant-ph/0005055v1'
python3 "$skill/scripts/choose_paper.py" --metadata-root ../qatlib-metadata-paired --seed my-draw > ../paper-draw.json
python3 "$skill/scripts/choose_paper.py" --metadata-root ../qatlib-metadata-paired --replay ../paper-draw.json
```

抽选回执记录公开提交、种子和候选池摘要。动手前请核对已有模块、书目及开放 PR 是否已覆盖同一结论。PR 中列出原文固定链接、SHA-256、定理或页码、精确 Lean 声明 FQN、受测提交和验证结果；Metadata 与 Lean 变更分开准备。

## 代码与证明规范

- **定位合适层级（单向依赖 `Foundations ← Concepts ← Papers`）**：
  - 通用线性代数、算子范数、CPTP 量子信道、测量与执行模型放入 `Qatlib/Foundations/`（不依赖 `Concepts` 或 `Papers`）；
  - 跨论文复用的算法原语（如块编码、QSVT/QSP、振幅放大、量子游走、对手下界等）放入 `Qatlib/Concepts/`（不依赖 `Papers`）；
  - 具体学术论文的定理与复杂度界放入 `Qatlib/Papers/`。
- **最小化 `import` 范围**：各具体模块应只 `import` 实际依赖的上游文件，不在库内普通文件中直接 `import Qatlib` 总入口，以免增大编译依赖扇出。
- **文档注释**：每个模块文件顶部需包含 `/-! ... -/` 模块说明，公共定义（`def` / `structure`）与主定理（`theorem` / `lemma`）需附带清晰的 `/-- ... -/` 数学文档注释。
- **完整证明与零警告**：合入主分支的代码禁止包含 `sorry`/`admit`、`native_decide`、`debug.skipKernelTC`、自定义 `axiom`（仅允许 Lean 标准公理 `propext`、`Quot.sound`、`Classical.choice`）或文件级 `set_option warningAsError false`，且全库默认启用 `autoImplicit = false`。
- **陈述忠实度（Statement Fidelity）**：`Qatlib/Papers/` 中的定理必须忠实反映原论文的隐含前提（例如欧氏 $\ell_2$ 范数、归一化概率分布、受实际执行轨迹约束的查询/门复杂度），不得用未受约束的结构体字段构造空洞结论，也不得将未证明的 `Prop` 定义命名为已证定理（若仅登记开放问题或规格说明，须以 `_statement` / `Spec` 结尾并在文档开头明确标注）。
- **外部代码来源说明**：若 PR 中移植或改编自其他开源项目或代码库，必须在根目录 `NOTICE`、对应文件头（保留原版权声明并注明上游仓库与 commit）及 PR 描述中完整披露。

## 提交 Pull Request 前的自检

```bash
# 1. 零警告编译受影响的模块
lake --wfail build <YourModule>

# 2. 运行静态风格、模块导入、语义忠实度检查，并验证内核公理合规
lake lint
lake exe audit
```

## 开源协议

提交代码即表示你同意所贡献的内容按仓库根目录的 [Apache License 2.0](./LICENSE) 协议发布。
