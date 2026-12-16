# Library Architecture & Module Design

> 🌐 [中文版](./architecture.md)

## 1. Layered Dependency Structure

The `Qatlib` module tree under [`Qatlib/`](../Qatlib) is organized bottom-up into three layers with strictly one-way dependencies (`Foundations ← Concepts ← Papers`, enforced by `lake lint`):

1. **[`Qatlib/Foundations/`](../Qatlib/Foundations) (Shared Mathematical Structures & Base Semantics)**
   Provides foundational mathematical infrastructure with no dependencies on `Concepts` or `Papers`:
   - Matrix analysis and operator norms (operator norm, trace norm, Schatten norms, positive semidefinite order, and mixed-state fidelity);
   - Probability and concentration inequalities, graph structures and Laplacians, primality and group order foundations;
   - Finite-precision arithmetic, bit-word codecs, numerical error propagation, and time-evolution propagators.

2. **[`Qatlib/Concepts/`](../Qatlib/Concepts) (Reusable Domain Theories, Algorithmic Frameworks & Complexity Interfaces)**
   Built on `Foundations`, this layer captures reusable domain theories, algorithmic primitives, lower-bound frameworks, and execution accounting (including generalizable frameworks extracted from individual papers):
   - Quantum channels (CPTP, Stinespring, Choi–Kraus), quantum entropy, entanglement, instruments, hybrid quantum-classical execution (`Execution`), and resource accounting (`ResourceBounds`);
   - Block-encoding algebra (`BlockEncoding`), quantum signal processing (`QspSimulation`, `SignalPrimitive`), and quantum singular value transformation (`QsvtCore`, `QsvtLinearSolve`, `HhlAlgorithms`);
   - Linear combination of unitaries (LCU), amplitude amplification and estimation (`AmplitudeCore`, `AmplitudeSearch`), period sampling and HSP recovery (`PeriodSampling`, `HspRecovery`, `AbelianDecoders`);
   - Quantum walk frameworks (`WalkSearch`), polynomial degree method (`QueryComplexity`), and adversary lower bounds (`AdversaryBounds`);
   - Fermionic mappings (`FermionAlgebra`), bosonic Fock spaces (`BosonFock`), tensor networks (`TensorNetwork`), error-correction decoders (`CodingDecoding`), and SDP duality/solvers (`SdpDuality`, `SdpMmwSolver`).

3. **[`Qatlib/Papers/`](../Qatlib/Papers) (Paper-Specific Formalizations & Resource Analyses)**
   Built on `Foundations` and `Concepts`, each directory (`<TopicOrAuthor><YY>`, such as `GroverSearch96`, `SolovayKitaev05`, `QSingValue19`, `ClassShadows20`, `ECDLPResource17`) formalizes selected model definitions, technical lemmas, main theorems (typically under `MainResults/`), and end-to-end resource bounds from a specific paper.

## 2. Module Layout & Naming Conventions

To keep namespaces predictable and minimize compilation fan-out across thousands of files, `Qatlib` follows these conventions:

- **Strict `UpperCamelCase` module paths**: Every directory and `.lean` file stem uses `UpperCamelCase` (e.g., `Qatlib/Concepts/Linear/Transforms/QsvtCore/`, `Qatlib/Papers/GroverSearch96/`).
- **Topic-focused splitting of definitions and proofs**: In multi-file directories, core data structures and model definitions live in `Defs.lean`, `*Defs.lean`, or `Basic.lean`, technical lemmas are split into focused topic files, and paper endpoint theorems are grouped under `MainResults/`.
- **Targeted leaf imports**: `Qatlib.Foundations`, `Qatlib.Concepts`, and `Qatlib.Papers` serve as directory/namespace prefixes; modules should import the specific leaf modules they need (e.g., `import Qatlib.Papers.GroverSearch96.MainResults.GainConvergence`) rather than the top-level `Qatlib` umbrella module.

Shared module paths follow `Layer.Area.Topic.Object`, with further components for operations or proofs when useful. Papers keep their bibliographic key. Consult the [import migration table](module-moves.tsv) for exact leaf imports. Change import lines only. Declaration names and namespaces remain stable. A mathematical object may have several representations or span multiple source layers.

### Independent portal updates

Changes restricted to the explicit allowlist of README, page templates, readers and documentation assets may deploy GitHub Pages independently, without a mathematical library release, a new Lean cache, Metadata pairing, or tag. The deployed `site-release.json` records the mathematical revision as `revision` and the page revision as `portal_revision`. The portal uses the most recent paired mathematical revision separated only by portal commits. Changes to Lean files, toolchain, Lake configuration/locks, audit workflows or unclassified paths still require the formal release process.

Generated per-directory READMEs are retired from the Lean source tree. The pinned Metadata repository and GitHub Pages provide paper, unit, theorem and relation browsing. Project documentation, mathematical source and license files remain.

## Independent paper libraries

A [paper record](https://quantum-atlas-ai.github.io/qatlib/en/papers.html) belongs to one repository at a specific version. Follow its tag to inspect the source and its own dependency lock. A citation between domains creates no Lake dependency. The compiler and transitive axiom audit use the same build outputs. Schema and reader validation runs separately, without Lean. The browser reads the stable snapshot while development continues on the main branch.
