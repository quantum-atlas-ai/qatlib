<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="./.github/assets/qatlib-wordmark-dark.svg" />
  <source type="image/svg+xml" srcset="./.github/assets/qatlib-wordmark.svg" />
  <img src="./.github/assets/qatlib-wordmark.png" alt="Qatlib" width="360" height="87" />
</picture>

**面向量子计算与量子信息的 Lean 4 形式化库**

[![Lint](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/lint.yml/badge.svg)](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/lint.yml)
[![Build](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/build.yml/badge.svg)](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/build.yml)
[![Cache](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/publish-cache.yml/badge.svg)](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/publish-cache.yml)
[![Qatlib](https://img.shields.io/badge/Qatlib-Portal-blue)](https://quantum-atlas-ai.github.io/qatlib/)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](./LICENSE)

[![Lean 4](https://img.shields.io/badge/Lean-v4.35.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.35.0)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.35.0-blue)](https://github.com/leanprover-community/mathlib4)
[![Physlib](https://img.shields.io/badge/Physlib-v4.35.0-blue)](https://github.com/leanprover-community/physlib)

简体中文 ｜ [English](./README.en.md)

[模块树与定理检索](https://quantum-atlas-ai.github.io/qatlib/units.html) ｜ [论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html) ｜ [各仓版本](https://quantum-atlas-ai.github.io/qatlib/papers.html?tab=build)

</div>

---

## <a id="overview"></a>简介

**Qatlib** 是面向量子计算与量子信息的 [Lean 4](https://lean-lang.org/) 形式化库，构建于 [`mathlib4`](https://github.com/leanprover-community/mathlib4) 之上，并直接依赖 [`Physlib`](https://github.com/leanprover-community/physlib)。

库中涵盖数学基础、可复用的算法原语，以及文献中的定理与资源复杂度界。

### 选择合适的仓库

- **Qatlib** 提供 Foundations 通用定义与引理、Concepts 可复用模型与算法接口，以及 Papers 中的论文结果。Papers 以 [Quantum Algorithm Zoo 的参考文献](https://quantumalgorithmzoo.org/#references)为收录范围。论文库分别列出[已核实条目](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=Qatlib&group=zoo)和[来源待核条目](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=Qatlib&group=review)。任何来源的论文都可以贡献通用数学接口。
- **领域论文仓**（`Qatlib<PaperDomain>`）维护各领域的论文证明、原文勘误和覆盖记录。每个仓库仅直接依赖 Qatlib，独立锁定主库版本、构建和发布。组合多个仓库前，请在[各仓版本](https://quantum-atlas-ai.github.io/qatlib/papers.html?tab=build)核对 Qatlib 提交和 Lean 工具链。文献互引通过 Metadata 查询，跨领域共享的数学接口由主库提供。
- **[计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)** 提供可选的有限计算、外部固定版本引用和手动验证任务。需要时再领取对应归档。

### 从 v2026.12.11 迁移

[论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html)将 548 条原主库记录分配到 14 个领域仓。打开旧链接或按论文 ID 检索，即可找到接收仓、逐项结论与勘误。旧综述只保留历史记录。新增论文应有明确可形式化的数学结论。

使用迁出的证明时，请根据[归属表](./scripts/site/paper-transfers.json)定位目标论文，采用接收仓发行标签中的 Lake 配置，直接导入相应叶模块。只需共用的 Foundations、Concepts 或保留接口时，原有导入路径继续有效。主库为已有依赖与证据保留 54 个论文模块，其论文记录归领域仓维护。

### <a id="status-provenance"></a>项目现状、覆盖边界与来源说明（Status & Provenance）

- **内核健全性保证**：本仓所有合入 `Qatlib` 模块均通过 Lean 4 内核级环境审计（[`lake exe audit`](./scripts/audit.lean)），确保传递公理闭包严格落于三条标准公理 `{propext, Classical.choice, Quot.sound}` 之内（零 `sorryAx`、零 `native_decide`、零自定义公理），并配合静态语义与卫生门禁（[`scripts/lint.lean`](./scripts/lint.lean)）。
- **文献形式化范围**可在模块顶部的 `/-! ... -/` 和[论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=Qatlib)逐项核对。有的证明覆盖核心定理与资源上下界，有的仅覆盖关键引理、条件归约或参数算术，还有的给出原文前提修正与反例。Lean 内核检查形式陈述的证明，与原文的一致性需要另行核对。如发现偏差，请提交 [**Statement Fidelity Report**](https://github.com/quantum-atlas-ai/qatlib/issues/new?template=statement_fidelity.md)。
- **AI 辅助构建披露**：本库大规模采用 AI 智能体辅助形式化撰写与重构，由 Lean 4 内核类型检查器、自动化静态/语义门禁与人工抽检共同把关（参见 [`Physlib`](https://github.com/leanprover-community/physlib) 与 [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) 的社区披露实践）。
- **第三方开源致谢**：部分复分析与逼近论基础组件改编自 [TauCeti](https://github.com/TauCetiProject/TauCeti) 与 [CausalSmith / Causalean](https://github.com/Jiyuan-Tan/CausalSmith)（均为 Apache-2.0），完整归属与上游版本记录见根目录 [`NOTICE`](./NOTICE)。

## <a id="installation"></a>安装与使用

如尚未安装 Lean 4 与 `elan`，请先参考 [Lean 4 官方安装指南](https://lean-lang.org/lean4/doc/quickstart.html) 或 [mathlib4 安装说明](https://leanprover-community.github.io/get_started.html)。

使用发行标签或完整提交固定数学版本，并以该版本的 `lean-toolchain` 选择 Lean。工具链基线标签 `v4.35.0` 指向首次支持该工具链的快照。

**如何选择版本。** 数学内容使用不可变的 `vYYYY.M.N` 标签，按 UTC 月份从 1 开始计数。以 [CHANGELOG](CHANGELOG.md) 核对迁移范围、导入路径和配套数据。新配对采用相同的主库与 [Metadata](https://github.com/quantum-atlas-ai/qatlib-metadata) 发行号，数据格式仍为 v4。旧版 `v2026.12.9` 对应 Metadata `v4.0.6`。精确复现时，检查 Metadata 的 `qatlib-<完整公开提交 SHA>` 标签及 manifest，再保存下游的 `lake-manifest.json`。

### <a id="as-dependency"></a>作为下游依赖引入

从[发行版](https://github.com/quantum-atlas-ai/qatlib/releases)中选择一个快照，让下游项目使用该版的 `lean-toolchain`。以下是使用 `leanprover/lean4:v4.35.0` 的 `lakefile.toml` 示例。

```toml
[[require]]
name = "Qatlib"
git = "https://github.com/quantum-atlas-ai/qatlib.git"
rev = "v2026.12.16"
```

通过[模块目录](https://quantum-atlas-ai.github.io/qatlib/units.html)按基础层、概念层和数学主题定位定理。在[论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html)查阅独立领域仓、证明边界及原文勘误。每个领域仓只直接依赖 Qatlib，按自身标签独立发布。

首次添加依赖时，在下游项目运行 `lake update Qatlib`，保存生成的锁文件。使用单个结果时，先按模块取回所需构件。Qatlib 构件缺失时命令会停止。

```bash
lake exe Qatlib/get_cache --only Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
```

在 Lean 文件中导入同一模块。

```lean
import Qatlib.Papers.GroverSearch96.MainResults.GainConvergence

#check Qatlib.Papers.GroverSearch96.MainResults.gain_formula
```

### <a id="local-development"></a>本地开发与构建

```bash
git clone https://github.com/quantum-atlas-ai/qatlib.git
cd qatlib

lake exe get_cache --plan Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
lake exe get_cache --source Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
```

以上命令先列出构建范围，再复用上游依赖并编译所选 Qatlib 源码。全新克隆可验证从头构建，重复运行可续编。按需取缓存与全库验证的区别见[首次构建指南](./docs/getting-started.md#first-build)。

如需全库检查，单独运行以下命令，可能耗时数小时。

```bash
lake exe get_cache
lake build Qatlib
lake lint
lake exe audit
```

在 Visual Studio Code 中开发时，请通过 **File → Open Folder** 直接打开仓库根目录（切勿只打开子文件夹，以确保 Lean 4 扩展正确识别 `lean-toolchain`、`lakefile.toml` 与 `.lake` 缓存）。

## <a id="structure"></a>目录组织与涵盖领域

[`Qatlib/`](./Qatlib) 按依赖与复用角色自底向上组织为三层（单向依赖 `Foundations ← Concepts ← Papers`）：

- **[`Qatlib/Foundations/`](./Qatlib/Foundations)**：底层通用数学结构与基础语义（矩阵分析、算子范数、Schatten 范数、纯态与混合态代数、概率统计与集中不等式、图结构与拉普拉斯算子、有限精度算术与数值误差分析、时间演化基础）。
- **[`Qatlib/Concepts/`](./Qatlib/Concepts)**：可复用的专题理论、核心算法框架与复杂度分析接口（量子信道与量子熵、块编码、QSVT/QSP、LCU、振幅放大与估计、周期采样与隐藏子群恢复、量子游走、多项式度数界与对手下界、费米子/玻色子代数、编码与解码、执行语义与资源记账等）。
- **[`Qatlib/Papers/`](./Qatlib/Papers)**：按代表性文献组织的选定定义、引理、主定理与资源复杂度分析。

下表从研究主题角度提供内容导航（各方向存在交叉，所列目录为当前实现的代表性入口）：

| 领域 | 涵盖主题 | 代表性子目录 |
|---|---|---|
| **1. 量子计算模型、执行语义与资源记账** | 量子电路模型、量子图灵机、基于测量的量子计算（MBQC）、Solovay–Kitaev 编译、量子-经典协同执行、有限精度与经典磁带代价、以及 Query / Gate / Ancilla / Depth 资源记账 | [`Qatlib/Concepts/Execution/`](./Qatlib/Concepts/Execution)<br>[`Qatlib/Concepts/Execution/Cost/ResourceBounds/`](./Qatlib/Concepts/Execution/Cost/ResourceBounds)<br>[`Qatlib/Foundations/Execution/Precision/FinitePrecision/`](./Qatlib/Foundations/Execution/Precision/FinitePrecision)<br>[`Qatlib/Concepts/Circuit/Measurement/MbqcFlow/`](./Qatlib/Concepts/Circuit/Measurement/MbqcFlow)<br>[`QatlibQuantumCircuits/Papers/QCircuitYao93/`](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/tree/v2026.12.2/QatlibQuantumCircuits/Papers/QCircuitYao93)<br>[`Qatlib/Papers/SolovayKitaev05/`](./Qatlib/Papers/SolovayKitaev05) |
| **2. 量子信息论、信道、纠缠、层析与精密测量** | CPTP 量子信道、Stinespring 扩张、Choi–Kraus 表示、量子熵与相对熵、纠缠判据与 LOCC、经典影子与多观测量估计（Classical Shadows）、量子精密测量 | [`Qatlib/Concepts/Information/Channels/ChannelTheory/`](./Qatlib/Concepts/Information/Channels/ChannelTheory)<br>[`Qatlib/Concepts/Information/Entropy/QuantumEntropy/`](./Qatlib/Concepts/Information/Entropy/QuantumEntropy)<br>[`Qatlib/Concepts/Information/Entropy/Entanglement/`](./Qatlib/Concepts/Information/Entropy/Entanglement)<br>[`Qatlib/Concepts/Information/Statistics/ShadowModels/`](./Qatlib/Concepts/Information/Statistics/ShadowModels)<br>[`QatlibClassicalShadows/Papers/ClassShadows20/`](https://github.com/quantum-atlas-ai/QatlibClassicalShadows/tree/v2026.12.2/QatlibClassicalShadows/Papers/ClassShadows20)<br>[`QatlibQuantumMeasurement/Papers/QuantumMetro05/`](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/tree/v2026.12.2/QatlibQuantumMeasurement/Papers/QuantumMetro05) |
| **3. 量子搜索、量子游走与查询复杂度上下界** | Grover 搜索、振幅放大与估计、固定点搜索、Szegedy / Ambainis 离散与连续量子游走、元素互异性、多项式度数方法、对手下界（Adversary Method）与 Span Program | [`Qatlib/Concepts/Search/Amplitude/AmplitudeSearch/`](./Qatlib/Concepts/Search/Amplitude/AmplitudeSearch)<br>[`Qatlib/Concepts/Query/LowerBounds/QueryComplexity/`](./Qatlib/Concepts/Query/LowerBounds/QueryComplexity)<br>[`Qatlib/Concepts/Query/LowerBounds/AdversaryBounds/`](./Qatlib/Concepts/Query/LowerBounds/AdversaryBounds)<br>[`Qatlib/Concepts/Search/Walks/WalkSearch/`](./Qatlib/Concepts/Search/Walks/WalkSearch)<br>[`Qatlib/Papers/GroverSearch96/`](./Qatlib/Papers/GroverSearch96)<br>[`Qatlib/Papers/SpanProgram07/`](./Qatlib/Papers/SpanProgram07) |
| **4. 代数、数论与密码分析量子算法** | QFT 与 Fourier 采样、Shor 大数分解与离散对数周期恢复、椭圆曲线离散对数（ECDLP）资源分析、阿贝尔与非阿贝尔隐藏子群问题（HSP）、Simon 解码与对称密码量子分析、格问题条件归约 | [`Qatlib/Concepts/Algebraic/Fourier/PeriodSampling/`](./Qatlib/Concepts/Algebraic/Fourier/PeriodSampling)<br>[`Qatlib/Concepts/Math/Arithmetic/CurveGroups/`](./Qatlib/Concepts/Math/Arithmetic/CurveGroups)<br>[`Qatlib/Concepts/Algebraic/HiddenStructure/HspRecovery/`](./Qatlib/Concepts/Algebraic/HiddenStructure/HspRecovery)<br>[`Qatlib/Concepts/Algebraic/HiddenStructure/AbelianDecoders/`](./Qatlib/Concepts/Algebraic/HiddenStructure/AbelianDecoders)<br>[`Qatlib/Papers/ECDLPResource17/`](./Qatlib/Papers/ECDLPResource17)<br>[`Qatlib/Papers/DihedralHSP04/`](./Qatlib/Papers/DihedralHSP04) |
| **5. 量子线性代数、块编码与 QSVT / QSP** | 块编码（Block-Encoding）代数、量子信号处理（QSP）、量子奇异值变换（QSVT）、量子化（Qubitization）、线性组合酉算子（LCU）、HHL 与量子线性方程组求解、矩阵函数逼近 | [`Qatlib/Concepts/Linear/Access/BlockEncoding/`](./Qatlib/Concepts/Linear/Access/BlockEncoding)<br>[`Qatlib/Concepts/Linear/Transforms/QsvtCore/`](./Qatlib/Concepts/Linear/Transforms/QsvtCore)<br>[`Qatlib/Concepts/Linear/Solvers/QsvtLinearSolve/`](./Qatlib/Concepts/Linear/Solvers/QsvtLinearSolve)<br>[`Qatlib/Concepts/Linear/Solvers/HhlAlgorithms/`](./Qatlib/Concepts/Linear/Solvers/HhlAlgorithms)<br>[`Qatlib/Concepts/Linear/Transforms/SignalPrimitive/`](./Qatlib/Concepts/Linear/Transforms/SignalPrimitive)<br>[`Qatlib/Papers/QSingValue19/`](./Qatlib/Papers/QSingValue19) |
| **6. 哈密顿量模拟、开放量子系统与科学计算** | Lie–Trotter–Suzuki 乘积公式与交换子误差界、截断泰勒级数、QSP 哈密顿量模拟、LCHS 线性微分方程模拟、qDRIFT 随机哈密顿量模拟、Lindblad 演化、量子 Gibbs 态制备与蒙特卡洛估计 | [`Qatlib/Concepts/Dynamics/Products/TrotterFormula/`](./Qatlib/Concepts/Dynamics/Products/TrotterFormula)<br>[`Qatlib/Concepts/Linear/Transforms/QspSimulation/`](./Qatlib/Concepts/Linear/Transforms/QspSimulation)<br>[`Qatlib/Concepts/Dynamics/Evolution/LchsSimulation/`](./Qatlib/Concepts/Dynamics/Evolution/LchsSimulation)<br>[`Qatlib/Concepts/Dynamics/OpenSystems/LindbladFlow/`](./Qatlib/Concepts/Dynamics/OpenSystems/LindbladFlow)<br>[`Qatlib/Concepts/Dynamics/Thermal/QuantumGibbs/`](./Qatlib/Concepts/Dynamics/Thermal/QuantumGibbs)<br>[`QatlibQuantumSimulation/Papers/TrotterError19/`](https://github.com/quantum-atlas-ai/QatlibQuantumSimulation/tree/v2026.12.2/QatlibQuantumSimulation/Papers/TrotterError19) |
| **7. 多体物理、量子化学与张量网络** | Jordan–Wigner 与 Bravyi–Kitaev 费米子映射、玻色 Fock 空间、量子化学模拟与张量网络 | [`Qatlib/Concepts/ManyBody/Particles/FermionAlgebra/`](./Qatlib/Concepts/ManyBody/Particles/FermionAlgebra)<br>[`Qatlib/Concepts/ManyBody/Particles/BosonFock/`](./Qatlib/Concepts/ManyBody/Particles/BosonFock)<br>[`Qatlib/Concepts/ManyBody/Networks/TensorNetwork/`](./Qatlib/Concepts/ManyBody/Networks/TensorNetwork)<br>[`Qatlib/Papers/BKFermion17/`](./Qatlib/Papers/BKFermion17)<br>[`QatlibQuantumSimulation/Papers/QChemistry14/`](https://github.com/quantum-atlas-ai/QatlibQuantumSimulation/tree/v2026.12.2/QatlibQuantumSimulation/Papers/QChemistry14) |
| **8. 量子优化、量子机器学习与复杂性理论** | 绝热量子计算与能隙分析、QAOA 与 Overlap Gap 性质、量子半正定规划（SDP）求解器、局域哈密顿量与 QMA 完全性、量子主成分分析（qPCA）与变分电路可训练性分析 | [`Qatlib/Concepts/Optimization/Semidefinite/SdpDuality/`](./Qatlib/Concepts/Optimization/Semidefinite/SdpDuality)<br>[`Qatlib/Concepts/Optimization/Semidefinite/SdpMmwSolver/`](./Qatlib/Concepts/Optimization/Semidefinite/SdpMmwSolver)<br>[`Qatlib/Concepts/Query/Classes/QmaCompleteness/`](./Qatlib/Concepts/Query/Classes/QmaCompleteness)<br>[`Qatlib/Papers/SDPBrandao16/`](./Qatlib/Papers/SDPBrandao16)<br>[`Qatlib/Papers/QAOAScaling23/`](./Qatlib/Papers/QAOAScaling23)<br>[`Qatlib/Papers/Trainability23/`](./Qatlib/Papers/Trainability23) |
| **9. 量子纠错（QEC）** | 稳定子与 CSS 码构造、相干恢复、码参数证书、综合征提取线路与译码 | [`Qatlib/Concepts/Coding/Codes/ErrorCorrection/`](./Qatlib/Concepts/Coding/Codes/ErrorCorrection)<br>[`Qatlib/Concepts/Coding/Codes/CodeCert/`](./Qatlib/Concepts/Coding/Codes/CodeCert)<br>[`Qatlib/Concepts/Coding/Decoding/CodingDecoding/`](./Qatlib/Concepts/Coding/Decoding/CodingDecoding)<br>[`Qatlib/Concepts/Coding/Decoding/CssGreedyDecode/`](./Qatlib/Concepts/Coding/Decoding/CssGreedyDecode) |

详细模块组织与命名约定参见 [`docs/architecture.md`](./docs/architecture.md)。

## <a id="documentation"></a>文档与工具索引

- **[快速上手与缓存指南 (`docs/getting-started.md`)](./docs/getting-started.md)**：环境准备（`elan` 与 VS Code 配置）、三层缓存拉取机制（`lake-cache.toml`）、按需导入与增量构建说明。
- **[库架构与模块设计 (`docs/architecture.md`)](./docs/architecture.md)**：`Foundations / Concepts / Papers` 目录划分与模块命名约定。
- **[开发脚本与检查工具说明 (`scripts/README.md`)](./scripts/README.md)**：缓存拉取工具 `lake exe get_cache`、静态风格与导入检查器 `lake lint` 以及内核级零 `sorryAx` / 标准公理集验证器 `lake exe audit` 详细说明。
- **研究索引**：GitHub Pages 按需读取 [Qatlib Metadata](https://github.com/quantum-atlas-ai/qatlib-metadata) 的固定发行 tag，展示 Paper、Unit、Claim、Supplemental Result 与实际 Lean 定理；源码链接指向发版对应的精确代码。

## <a id="contributing"></a>参与贡献

欢迎通过 Issue 或 Pull Request 参与贡献。提交流程、代码风格与模块编写约定请阅读 [`CONTRIBUTING.md`](./CONTRIBUTING.md)（[English](./CONTRIBUTING.en.md)）。

## <a id="acknowledgements"></a>致谢

感谢 [Thomas J. Wang](https://github.com/JunkaiWang-TheoPhy) 对 KMS/GKSL 生成元归一化约定的澄清，以及相关 Lean 证明和 Pauli 反例的贡献。

## <a id="citation"></a>引用与协议

如果你在研究中使用了 Qatlib，欢迎引用本项目：

```bibtex
@software{qatlib,
  author  = {{Qatlib Contributors}},
  title   = {{Qatlib: The Lean Library for Formalized Quantum Computing and Quantum Information}},
  license = {Apache-2.0},
  url     = {https://github.com/quantum-atlas-ai/qatlib}
}
```

本项目采用 [Apache License 2.0](./LICENSE) 开源协议。
