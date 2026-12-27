<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="./.github/assets/qatlib-wordmark-dark.svg" />
  <source type="image/svg+xml" srcset="./.github/assets/qatlib-wordmark.svg" />
  <img src="./.github/assets/qatlib-wordmark.png" alt="Qatlib" width="360" height="87" />
</picture>

**The Lean 4 Library for Quantum Computing and Quantum Information**

[![Lint](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/lint.yml/badge.svg)](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/lint.yml)
[![Build](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/build.yml/badge.svg)](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/build.yml)
[![Cache](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/publish-cache.yml/badge.svg)](https://github.com/quantum-atlas-ai/qatlib/actions/workflows/publish-cache.yml)
[![Qatlib](https://img.shields.io/badge/Qatlib-Portal-blue)](https://quantum-atlas-ai.github.io/qatlib/en/)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](./LICENSE)

[![Lean 4](https://img.shields.io/badge/Lean-v4.35.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.35.0)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.35.0-blue)](https://github.com/leanprover-community/mathlib4)
[![Physlib](https://img.shields.io/badge/Physlib-v4.35.0-blue)](https://github.com/leanprover-community/physlib)

[简体中文](./README.md) ｜ English

[Module tree and theorem lookup](https://quantum-atlas-ai.github.io/qatlib/en/units.html) ｜ [Paper library](https://quantum-atlas-ai.github.io/qatlib/en/papers.html) ｜ [Library versions](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?tab=build)

</div>

---

## <a id="overview"></a>Overview

**Qatlib** is a [Lean 4](https://lean-lang.org/) library for quantum computing and quantum information, built on [`mathlib4`](https://github.com/leanprover-community/mathlib4), with a direct dependency on [`Physlib`](https://github.com/leanprover-community/physlib).

It formalizes mathematical foundations, reusable algorithmic primitives, and theorems and resource bounds from the literature.

### Choosing a repository

- **Qatlib** provides basic definitions and lemmas in Foundations, reusable models and algorithm interfaces in Concepts, and paper results in Papers. The paper library lists [matches to the Quantum Algorithm Zoo bibliography](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=Qatlib&group=zoo) and [sources under review](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=Qatlib&group=review) separately. See the [original bibliography](https://quantumalgorithmzoo.org/#references) for the scope of Papers. Results from any source can contribute reusable mathematics.
- **Domain libraries** (`Qatlib<PaperDomain>`) maintain paper proofs, source findings and coverage records. Each pins its own version of Qatlib as its only direct dependency and builds and releases independently. Compare [Qatlib commits and Lean toolchains](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?tab=build) before combining libraries. Follow citations through Metadata and import shared mathematical interfaces from Qatlib.
- **[Computational certificates](https://github.com/quantum-atlas-ai/qatlib-certificates)** provide optional finite computations, pinned external sources and manual verification jobs. Download the corresponding archive when needed.

### Moving from v2026.12.11

The [paper library](https://quantum-atlas-ai.github.io/qatlib/en/papers.html) maps 548 former core entries to 14 domain repositories. Follow the old paper link or look up its ID to find the current source, claim assessment and errata. Historical survey records stay accessible for provenance. New material must contain a specific mathematical claim.

For a proof that moved, use the destination library's tagged Lake configuration and import its leaf module. The [paper map](./scripts/site/paper-transfers.json) gives the destination paper ID. Avoid importing the aggregate root. For a theorem that stayed in Foundations, Concepts or a retained interface, keep the existing import. The 54 retained paper modules support downstream proofs or preserve evidence. Their paper records live with the domain libraries.

### <a id="status-provenance"></a>Status, Scope & Provenance

- **Kernel checks** use [`lake exe audit`](./scripts/audit.lean) to verify that the transitive axiom closure of each `Qatlib` module stays within Lean's three standard axioms `{propext, Classical.choice, Quot.sound}`. [`scripts/lint.lean`](./scripts/lint.lean) adds static checks.
- **Paper coverage** varies from proofs of main theorems and resource bounds to individual lemmas, conditional reductions, parameter analyses, premise corrections and counterexamples. Check each module's `/-! ... -/` header and the [paper library](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=Qatlib) for details. Lean checks the proof of the formal statement. Agreement with the source requires separate review. Please report discrepancies in a [**Statement Fidelity Report**](https://github.com/quantum-atlas-ai/qatlib/issues/new?template=statement_fidelity.md).
- **AI-assisted provenance**: Formalizations and refactorings in Qatlib are developed with substantial AI-agent assistance, verified by the Lean 4 kernel, automated static/semantic linters, and targeted human mathematical review.
- **Third-party acknowledgments**: Selected complex-analysis and polynomial-approximation components under `Qatlib/Foundations/Operator/Functions/CbmdAnalysis/` are adapted from [TauCeti](https://github.com/TauCetiProject/TauCeti) and [CausalSmith / Causalean](https://github.com/Jiyuan-Tan/CausalSmith) under Apache-2.0; full provenance and upstream commit SHAs are recorded in [`NOTICE`](./NOTICE).

## <a id="installation"></a>Installation & Usage

If you do not have Lean 4 and `elan` installed yet, follow the [official Lean 4 quickstart](https://lean-lang.org/lean4/doc/quickstart.html) or the [mathlib4 installation guide](https://leanprover-community.github.io/get_started.html).

Pin a snapshot or its full commit and use its `lean-toolchain` file for reproducible builds. The toolchain tag `v4.35.0` identifies the first release for that toolchain.

**Selecting a release.** Immutable `vYYYY.M.N` tags count snapshots from 1 in each UTC month. See the [changelog](CHANGELOG.md) for import changes and migrations. New paired releases use the same version for Qatlib and [Metadata](https://github.com/quantum-atlas-ai/qatlib-metadata), retaining schema v4. The earlier Qatlib `v2026.12.9` pairs with Metadata `v4.0.6`. Check the Metadata `qatlib-<full public commit SHA>` tag and manifest for the exact source identity. Commit the downstream `lake-manifest.json`.

### <a id="as-dependency"></a>Using `Qatlib` as a Dependency

Choose a [release](https://github.com/quantum-atlas-ai/qatlib/releases) and copy its `lean-toolchain` into your project. This example for `lakefile.toml` uses `leanprover/lean4:v4.35.0`.

```toml
[[require]]
name = "Qatlib"
git = "https://github.com/quantum-atlas-ai/qatlib.git"
rev = "v2026.12.16"
```

Browse [modules](https://quantum-atlas-ai.github.io/qatlib/en/units.html) by layer and mathematical topic. The [paper library](https://quantum-atlas-ai.github.io/qatlib/en/papers.html) links each domain repository to its proof coverage and source findings. Each domain library depends directly on Qatlib alone and publishes its own version tags.

When first adding the dependency, run `lake update Qatlib` in the downstream project. Commit the resulting lock file. For a single result, ask Lake to prepare just its dependencies. This command stops on a missing Qatlib artifact.

```bash
lake exe Qatlib/get_cache --only Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
```

Use the same module in your Lean file.

```lean
import Qatlib.Papers.GroverSearch96.MainResults.GainConvergence

#check Qatlib.Papers.GroverSearch96.MainResults.gain_formula
```

### <a id="local-development"></a>Local Development & Building

```bash
git clone https://github.com/quantum-atlas-ai/qatlib.git
cd qatlib

lake exe get_cache --plan Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
lake exe get_cache --source Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
```

This builds the selected Qatlib sources with prebuilt upstream dependencies. Use a fresh clone for a clean build. Repeat the same command to resume. See the [first-build guide](./docs/getting-started.en.md#first-build) for cache-only use and full verification.

Run the following separately for whole-library checks. These commands can take hours.

```bash
lake exe get_cache
lake build Qatlib
lake lint
lake exe audit
```

When working in Visual Studio Code, open the top-level `qatlib` directory (**File → Open Folder**) rather than a subdirectory so the Lean 4 extension locates `lean-toolchain`, `lakefile.toml`, and `.lake`.

## <a id="structure"></a>Repository Structure & Topics Covered

[`Qatlib/`](./Qatlib) is organized bottom-up into three layers by dependency and reuse role (strictly one-way `Foundations ← Concepts ← Papers`):

- **[`Qatlib/Foundations/`](./Qatlib/Foundations)**: Shared mathematical structures and core semantics (matrix analysis, operator and Schatten norms, pure and mixed state algebra, probability and concentration inequalities, graph Laplacians, finite-precision arithmetic and numerical error bounds, time-evolution foundations).
- **[`Qatlib/Concepts/`](./Qatlib/Concepts)**: Reusable domain theories, algorithmic frameworks, and complexity interfaces (quantum channels and entropy, block-encoding algebra, QSVT/QSP, LCU, amplitude amplification and estimation, period sampling and HSP recovery, quantum walks, polynomial degree and adversary lower bounds, fermionic/bosonic algebras, coding and decoding, execution semantics, and resource accounting).
- **[`Qatlib/Papers/`](./Qatlib/Papers)**: Selected definitions, lemmas, main theorems, and resource complexity analyses organized by research paper.

The table groups the library by research area and lists representative directories.

| Area | Topics | Representative Directories |
|---|---|---|
| **1. Quantum Computation Models, Execution Semantics & Resource Accounting** | Quantum circuit model, quantum Turing machines, measurement-based quantum computation (MBQC), Solovay–Kitaev compilation, hybrid quantum-classical execution, finite-precision and classical tape costs, and query/gate/ancilla/depth accounting | [`Qatlib/Concepts/Execution/`](./Qatlib/Concepts/Execution)<br>[`Qatlib/Concepts/Execution/Cost/ResourceBounds/`](./Qatlib/Concepts/Execution/Cost/ResourceBounds)<br>[`Qatlib/Foundations/Execution/Precision/FinitePrecision/`](./Qatlib/Foundations/Execution/Precision/FinitePrecision)<br>[`Qatlib/Concepts/Circuit/Measurement/MbqcFlow/`](./Qatlib/Concepts/Circuit/Measurement/MbqcFlow)<br>[`QatlibQuantumCircuits/Papers/QCircuitYao93/`](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/tree/v2026.12.2/QatlibQuantumCircuits/Papers/QCircuitYao93)<br>[`Qatlib/Papers/SolovayKitaev05/`](./Qatlib/Papers/SolovayKitaev05) |
| **2. Quantum Information, Channels, Entanglement, Tomography & Metrology** | CPTP quantum channels, Stinespring dilation, Choi–Kraus representation, von Neumann and relative entropy, entanglement criteria and LOCC, classical shadows and multi-observable estimation, and quantum metrology | [`Qatlib/Concepts/Information/Channels/ChannelTheory/`](./Qatlib/Concepts/Information/Channels/ChannelTheory)<br>[`Qatlib/Concepts/Information/Entropy/QuantumEntropy/`](./Qatlib/Concepts/Information/Entropy/QuantumEntropy)<br>[`Qatlib/Concepts/Information/Entropy/Entanglement/`](./Qatlib/Concepts/Information/Entropy/Entanglement)<br>[`Qatlib/Concepts/Information/Statistics/ShadowModels/`](./Qatlib/Concepts/Information/Statistics/ShadowModels)<br>[`QatlibClassicalShadows/Papers/ClassShadows20/`](https://github.com/quantum-atlas-ai/QatlibClassicalShadows/tree/v2026.12.2/QatlibClassicalShadows/Papers/ClassShadows20)<br>[`QatlibQuantumMeasurement/Papers/QuantumMetro05/`](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/tree/v2026.12.2/QatlibQuantumMeasurement/Papers/QuantumMetro05) |
| **3. Quantum Search, Quantum Walks & Query Complexity Upper and Lower Bounds** | Grover search, amplitude amplification and estimation, fixed-point search, Szegedy and Ambainis discrete/continuous quantum walks, element distinctness, polynomial degree method, adversary lower bounds, and span programs | [`Qatlib/Concepts/Search/Amplitude/AmplitudeSearch/`](./Qatlib/Concepts/Search/Amplitude/AmplitudeSearch)<br>[`Qatlib/Concepts/Query/LowerBounds/QueryComplexity/`](./Qatlib/Concepts/Query/LowerBounds/QueryComplexity)<br>[`Qatlib/Concepts/Query/LowerBounds/AdversaryBounds/`](./Qatlib/Concepts/Query/LowerBounds/AdversaryBounds)<br>[`Qatlib/Concepts/Search/Walks/WalkSearch/`](./Qatlib/Concepts/Search/Walks/WalkSearch)<br>[`Qatlib/Papers/GroverSearch96/`](./Qatlib/Papers/GroverSearch96)<br>[`Qatlib/Papers/SpanProgram07/`](./Qatlib/Papers/SpanProgram07) |
| **4. Algebraic, Number-Theoretic & Cryptanalytic Quantum Algorithms** | QFT and Fourier sampling, Shor's factoring and discrete-log period recovery, elliptic-curve discrete logarithm (ECDLP) resource estimates, abelian and non-abelian hidden subgroup problems (HSP), Simon decoding and symmetric cryptanalysis, conditional lattice reductions | [`Qatlib/Concepts/Algebraic/Fourier/PeriodSampling/`](./Qatlib/Concepts/Algebraic/Fourier/PeriodSampling)<br>[`Qatlib/Concepts/Math/Arithmetic/CurveGroups/`](./Qatlib/Concepts/Math/Arithmetic/CurveGroups)<br>[`Qatlib/Concepts/Algebraic/HiddenStructure/HspRecovery/`](./Qatlib/Concepts/Algebraic/HiddenStructure/HspRecovery)<br>[`Qatlib/Concepts/Algebraic/HiddenStructure/AbelianDecoders/`](./Qatlib/Concepts/Algebraic/HiddenStructure/AbelianDecoders)<br>[`Qatlib/Papers/ECDLPResource17/`](./Qatlib/Papers/ECDLPResource17)<br>[`Qatlib/Papers/DihedralHSP04/`](./Qatlib/Papers/DihedralHSP04) |
| **5. Quantum Linear Algebra, Block-Encoding & QSVT / QSP** | Block-encoding algebra, quantum signal processing (QSP), quantum singular value transformation (QSVT), qubitization, linear combination of unitaries (LCU), HHL and quantum linear systems, and matrix function approximation | [`Qatlib/Concepts/Linear/Access/BlockEncoding/`](./Qatlib/Concepts/Linear/Access/BlockEncoding)<br>[`Qatlib/Concepts/Linear/Transforms/QsvtCore/`](./Qatlib/Concepts/Linear/Transforms/QsvtCore)<br>[`Qatlib/Concepts/Linear/Solvers/QsvtLinearSolve/`](./Qatlib/Concepts/Linear/Solvers/QsvtLinearSolve)<br>[`Qatlib/Concepts/Linear/Solvers/HhlAlgorithms/`](./Qatlib/Concepts/Linear/Solvers/HhlAlgorithms)<br>[`Qatlib/Concepts/Linear/Transforms/SignalPrimitive/`](./Qatlib/Concepts/Linear/Transforms/SignalPrimitive)<br>[`Qatlib/Papers/QSingValue19/`](./Qatlib/Papers/QSingValue19) |
| **6. Hamiltonian Simulation, Open Systems & Scientific Computing** | Lie–Trotter–Suzuki product formulas and commutator error bounds, truncated Taylor series, QSP Hamiltonian simulation, LCHS linear differential equation simulation, qDRIFT randomized Hamiltonian simulation, Lindblad evolution, quantum Gibbs sampling, and Monte Carlo estimation | [`Qatlib/Concepts/Dynamics/Products/TrotterFormula/`](./Qatlib/Concepts/Dynamics/Products/TrotterFormula)<br>[`Qatlib/Concepts/Linear/Transforms/QspSimulation/`](./Qatlib/Concepts/Linear/Transforms/QspSimulation)<br>[`Qatlib/Concepts/Dynamics/Evolution/LchsSimulation/`](./Qatlib/Concepts/Dynamics/Evolution/LchsSimulation)<br>[`Qatlib/Concepts/Dynamics/OpenSystems/LindbladFlow/`](./Qatlib/Concepts/Dynamics/OpenSystems/LindbladFlow)<br>[`Qatlib/Concepts/Dynamics/Thermal/QuantumGibbs/`](./Qatlib/Concepts/Dynamics/Thermal/QuantumGibbs)<br>[`QatlibQuantumSimulation/Papers/TrotterError19/`](https://github.com/quantum-atlas-ai/QatlibQuantumSimulation/tree/v2026.12.2/QatlibQuantumSimulation/Papers/TrotterError19) |
| **7. Many-Body Physics, Quantum Chemistry & Tensor Networks** | Jordan–Wigner and Bravyi–Kitaev fermionic mappings, bosonic Fock spaces, quantum chemistry simulation, and tensor networks | [`Qatlib/Concepts/ManyBody/Particles/FermionAlgebra/`](./Qatlib/Concepts/ManyBody/Particles/FermionAlgebra)<br>[`Qatlib/Concepts/ManyBody/Particles/BosonFock/`](./Qatlib/Concepts/ManyBody/Particles/BosonFock)<br>[`Qatlib/Concepts/ManyBody/Networks/TensorNetwork/`](./Qatlib/Concepts/ManyBody/Networks/TensorNetwork)<br>[`Qatlib/Papers/BKFermion17/`](./Qatlib/Papers/BKFermion17)<br>[`QatlibQuantumSimulation/Papers/QChemistry14/`](https://github.com/quantum-atlas-ai/QatlibQuantumSimulation/tree/v2026.12.2/QatlibQuantumSimulation/Papers/QChemistry14) |
| **8. Quantum Optimization, Quantum Machine Learning & Complexity** | Adiabatic quantum computation and spectral gap bounds, QAOA and the Overlap Gap Property, quantum semidefinite programming (SDP) solvers, local Hamiltonians and QMA completeness, quantum PCA, and variational circuit trainability | [`Qatlib/Concepts/Optimization/Semidefinite/SdpDuality/`](./Qatlib/Concepts/Optimization/Semidefinite/SdpDuality)<br>[`Qatlib/Concepts/Optimization/Semidefinite/SdpMmwSolver/`](./Qatlib/Concepts/Optimization/Semidefinite/SdpMmwSolver)<br>[`Qatlib/Concepts/Query/Classes/QmaCompleteness/`](./Qatlib/Concepts/Query/Classes/QmaCompleteness)<br>[`Qatlib/Papers/SDPBrandao16/`](./Qatlib/Papers/SDPBrandao16)<br>[`Qatlib/Papers/QAOAScaling23/`](./Qatlib/Papers/QAOAScaling23)<br>[`Qatlib/Papers/Trainability23/`](./Qatlib/Papers/Trainability23) |
| **9. Quantum Error Correction (QEC)** | Stabilizer and CSS code constructions, coherent recovery, code parameter certificates, syndrome extraction circuits, and decoding | [`Qatlib/Concepts/Coding/Codes/ErrorCorrection/`](./Qatlib/Concepts/Coding/Codes/ErrorCorrection)<br>[`Qatlib/Concepts/Coding/Codes/CodeCert/`](./Qatlib/Concepts/Coding/Codes/CodeCert)<br>[`Qatlib/Concepts/Coding/Decoding/CodingDecoding/`](./Qatlib/Concepts/Coding/Decoding/CodingDecoding)<br>[`Qatlib/Concepts/Coding/Decoding/CssGreedyDecode/`](./Qatlib/Concepts/Coding/Decoding/CssGreedyDecode) |

See [`docs/architecture.en.md`](./docs/architecture.en.md) for a detailed module overview.

## <a id="documentation"></a>Documentation & Tooling

- **[Getting Started & Cache Guide (`docs/getting-started.en.md`)](./docs/getting-started.en.md)**: Toolchain setup (`elan` and VS Code), three-tier cache architecture (`lake-cache.toml`), targeted imports, and incremental builds.
- **[Library Architecture & Module Overview (`docs/architecture.en.md`)](./docs/architecture.en.md)**: The `Foundations / Concepts / Papers` directory layout and module naming conventions.
- **[Scripts, Linter & Audit Reference (`scripts/README.en.md`)](./scripts/README.en.md)**: Details on `lake exe get_cache`, the static style/import linter `lake lint`, and the kernel-level zero-`sorryAx` / standard-axiom verifier `lake exe audit`.
- **Research index**: GitHub Pages reads the pinned release of [Qatlib Metadata](https://github.com/quantum-atlas-ai/qatlib-metadata) on demand, showing Papers, Units, Claims, Supplemental Results and exact Lean declarations with revision-pinned source links.

## <a id="contributing"></a>Contributing

Contributions via issues and pull requests are welcome. Please see [`CONTRIBUTING.en.md`](./CONTRIBUTING.en.md) ([中文版](./CONTRIBUTING.md)) for development workflow and style conventions.

## <a id="acknowledgements"></a>Acknowledgements

We thank [Thomas J. Wang](https://github.com/JunkaiWang-TheoPhy) for clarifying the normalization conventions of KMS/GKSL generators and contributing the accompanying Lean proofs and Pauli counterexample.

## <a id="citation"></a>Citation & License

If you use Qatlib in your research, please cite:

```bibtex
@software{qatlib,
  author  = {{Qatlib Contributors}},
  title   = {{Qatlib: The Lean Library for Formalized Quantum Computing and Quantum Information}},
  license = {Apache-2.0},
  url     = {https://github.com/quantum-atlas-ai/qatlib}
}
```

Licensed under the [Apache License 2.0](./LICENSE).
