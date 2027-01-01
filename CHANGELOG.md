# Changelog

All notable changes to **Qatlib** are documented in this file.

## Versioning Policy

* **Toolchain baseline tags (`v4.X.0`)**: Immutable tags pinned 1:1 to the initial
  verified snapshot for the Lean / Mathlib / Physlib `v4.X.0` toolchain.
* **Library snapshots (`vYYYY.M.N`)**: The library version records the UTC
  year, month and one-based release number within that month. For example,
  `v2026.12.9` is the ninth release in December 2026. Snapshot tags are
  immutable. See `lean-toolchain` for the Lean version of each snapshot.
* **Metadata pairing.** New library snapshots and their Metadata releases
  use the same calendar version. The Metadata schema stays at v4. Check
  the Metadata `qatlib-<full public commit SHA>` tag and manifest to resolve
  the exact pair. Existing releases keep their original tags.

* **Release history.** Entries use the UTC release date. A suffix such as
  `.2` distinguishes entries on the same day. The last number in a snapshot
  tag counts releases across the month. After selecting a version run
  `lake update Qatlib`, then `lake exe get_cache --only` with a module name.

## [2027-01-01] — Exact search, adiabatic gaps, and quantum simulation

Qatlib `v2027.1.1` adds 7,277 Lean modules and 28,837 named theorems across
41 papers on Lean 4.35.0.

### Added

* **Papers — Ordered search.** `OrderedSearch06` gives certificates for exact
  translation-invariant search on 6, 56, and 605 items with two, three, and
  four queries, respectively. For each budget it also proves infeasibility
  at the next size in the same model. A five-query construction handles
  5,001 items. The proofs connect Laurent polynomials and semidefinite
  feasibility to query circuits.
* **Papers — Quantum walks.** For continuous-time search on `J(n,3)` from
  the uniform state with one marked vertex, the two-term hopping rate of
  `JohnsonWalk16` gives success probability tending to one at time
  `π√N/2`, where `N` is the number of vertices. For every finite `n ≥ 6`,
  every constant hopping rate, and every measurement time, the success
  probability is strictly below one. Further results cover multiple marked
  vertices, strongly regular graphs, and search and communication on random
  graphs.
* **Papers — Adiabatic evolution and annealing.** For the cubic cost in
  `AdiabVsAnn02` with the prescribed driver and fixed integer `q ≥ 3`,
  the minimum gap along the interpolation is asymptotic to
  `A(q) n^(5/2) exp(−n S₀(q))`. The same positive prefactor and action
  apply in the symmetric subspace and in the full space. The bush example
  has a separate two-term expansion with an `O(1/n)` remainder for root
  field `n+1` and unit leaf fields.
* **Papers — Query algorithms.** The new proofs track the effects of integer
  stopping times, verification calls, and independent retries in amplitude
  amplification and counting. They also derive exact failure and expected query
  formulas for fixed-point search with two ancillas and analyze searches
  with advice.
* **Papers — Variational algorithms.** The QAOA results derive cut and
  constraint expectations from the circuit, bound the work of evaluating
  them, and certify depth-one optima for hypergraph arities three through
  six in the large-degree limit. For imaginary-time evolution, the
  high-temperature analysis tracks the cost of fitting local updates
  from measurement data under explicit input and locality assumptions.
* **Papers — Hamiltonian and open-system simulation.** The product-formula
  results distinguish phase error for a fixed system from cost bounds
  uniform in system size. For unbounded generators, the error estimates
  specify the domain and trajectory hypotheses needed for repeated steps.
  The Lindblad constructions account for sparse oracle access, auxiliary
  registers, and the gates used to achieve a prescribed diamond-norm error.

### Fixed

* In `OrderedInsert99`, `PolySeqExists` now compares the moduli of
  successive polynomial values at the prescribed roots, as in equation
  (4.10). The stronger pointwise equality remains available as
  `ValueMatchedSeqExists`, with a proof that it implies the modulus condition.

## [2026-12-27] — Sampling query programs, sharp block-encoding errors and Hamiltonian simulation

This release adds 32 library modules and 233 named theorems on Lean 4.35.0.

### Added

* **Concepts — Finite samples and query programs**:
  `FiniteHoeffding` bounds one-sided and two-sided deviations of empirical means
  for independent samples from a finite law. The score need only be bounded on
  outcomes of positive probability. `ProgramSampling` derives the product law for
  a fixed unitary query program on fresh copies of a normalized input. With bias
  at most `eta` and positive `eps, delta`, `sample_mean_resources` gives error
  below `eps + eta` with probability at least `1 - delta`, together with the
  exact totals for queries, gates and program size at the chosen sample count.
* **Concepts — Sharp product errors**:
  For block encodings on separate ancillas with positive scales `a, b` and
  nonnegative errors `d, e`, scaled identities on any nonempty data register
  attain the error `b*d + a*e + d*e`. A bound of `b` on the right target norm
  suffices for `b*d + a*e`.
* **Papers — Truncated Taylor simulation**:
  For nonnegative weights and duration, `TruncTaylor14` sums all ordered
  words of a finite unitary decomposition. For a finite Taylor prefix,
  it identifies the order distribution at the scaled segment duration.
  For a Hermitian sum with positive absolute coefficient mass, nonnegative
  time and positive tolerance, the reset-and-discard circuit uses a common
  cutoff for full segments and a shorter final segment. It attains the
  requested trace-norm error on states and finite diamond distance.
  For a Hermitian input with at most `d >= 1` nonzeros per column and entry
  bound `M`, take positive `t, eps` with `d^2 M t / eps >= 1`. An equal-weight
  decomposition approximates the input by one-sparse involutions on the same
  register. Given their exact column and phase table, the simulation uses
  `6 r K` reversible lookups and `r (12 K + 12)` fixed matrix instructions
  for `r` segments of degree `K`, including the adjoints.
* **Papers — Time-dependent evolution**:
  For a differentiable Hermitian field with norm and derivative bounds,
  `TruncTaylor14` retains repeated times on the ordered grid. Given exact
  nonnegative-weight unitary decompositions at the samples with each segment's
  scaled mean mass at most `log 2`, a coherent sample oracle implements the
  amplified circuit. For nonnegative time and positive tolerance it attains
  the requested final trace-norm error with `2 r K` forward calls, `r K` inverses
  and `r (6 K + 12)` fixed matrix instructions. Each of the `K` time labels uses
  `ceil(log2 M)` bits for `M` grid points, with a separate reusable address port.
  The counts treat routing, preparation and reflection as matrix operations.
* **Papers — Signed unitary sums and Suzuki formulas**:
  `HamLCUSim12` separates addition failures from joint and conditional
  subtraction probabilities. For `3r` attempts on a finite probability space,
  failure risk at most one half after each positive-mass history gives an
  overrun probability below `exp(-r/13)` when each failure costs one extra
  operation and the budget is `5r`. New proofs establish an attained
  coefficient maximum, corrected moment weights, small-step bounds for the
  reweighted recursive Suzuki products and an integer optimization criterion
  for the dominant cost factor.

### Changed

* The bilingual paper reader links claims to findings and shows the scope of
  individual declarations. It typesets supported formulas locally with KaTeX
  and lets readers switch back to the original TeX. On narrow screens,
  the selected section stays visible when following links on long pages.
* The getting-started guides use the matching `v2026.12.16` library and Metadata
  snapshots. The examples include exact imports and declaration checks.

### Fixed

* For the ordered one-qubit terms `2X, 2Z, -2(X+Z)`, `k = chi = 2` and any
  fixed integer terminal node at least four, the seventh-order error of the
  original `HamLCUSim12` formula violates its proposed ninth-order bound.
  Take input `|0⟩`, norm bound `h = 4`, terminal node 512, total time one
  and `eps = 5 * 40^9 / r^8`.
  For every sufficiently large integer `r`, the path of `r` consecutive
  successes has probability above `exp(-r/13)`. The output has trace distance
  above `eps` from the exact state, with the segment rule met at equality.
  For the protocol that stops at `r` successes, this violation of the
  sampled-output guarantee persists conditional on no addition errors
  for any finite continuation after the first failure.
* A two-node example separates the measured failure state from the normalized
  absolute-weight map of Eq. (53). For that map, the inverse bound holds at
  nonnegative time, positive order `k` and integer terminal node above `k`
  when `2 m k (5/3)^(k-1) h t <= 1/2` for `m` terms of norm at most `h`.
* With nonzero real weights of both signs, the deferred circuit attains the
  best single-outcome success probability under the coefficient condition
  (A3). For branches of opposite signs within operator distance `Delta`,
  the corrected failure lower bound is `4 kappa (1 - Delta^2/4) / (kappa+1)^2`.
  A family of linearly independent qubit gates attains it. In Figure 3 with
  `A = B = V₂`, the pair `I, iZ` at weights `2, -1` gives failure probability
  `4/9` on every unit input, below the proposed `8/9`.
* `QSingValue19` gives finite witnesses for the threshold-window operator
  estimate, sparse normalization and product errors. The threshold example
  uses a vector in the excluded window. `AdiabaticEvol00` proves that the
  maximum eigenvalue of the bush problem Hamiltonian is `n` for `n >= 1` leaves.
* Call Cards verify the paired theorem shards and retain named proofs when
  the optional object index classifies them as instances. Strict exports check
  the tracked Metadata files. Incremental updates handle moves and reversions.
  The portal resolves module owners, historical routes and bibliography links
  against the published versions.

---

## [2026-12-26] — Query programs, priced port compilation, Bell readout, amplification, concentration, and evolution bounds

### Added

* **Foundations — Ancilla-swap bridges and Hermitian evolution derivatives**:
  Add two lightweight Foundations leaves:
  - `Qatlib.Foundations.Information.States.PureStateMath.AncillaSwapBridge` (exact subsystem-swap equivalences between `partialTraceLeft` and `partialTraceRight` over `PolymorphicPartialTrace`, Kraus-branch discard decompositions, and polymorphic oblivious amplitude amplification cubic block identity and leak-free column recovery when `2 • (Jᴴ * U * J)` is unitary);
  - `Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv` (unitarity of `exp ((-I * t) • H)` for Hermitian `H`, exact Duhamel perturbation and parameter-derivative identities for `k ↦ exp (-I t (k L + H))` for general non-commuting Hermitian pairs `(L, H)`, and `L2Operator` Lipschitz and derivative norm bounds for `0 ≤ t`).
* **Concepts — Query programs, adaptive POVMs, and priced multi-port compilation**:
  Add sixteen modules under `Qatlib.Concepts.Execution.Programs.QPrograms` (`ProgramKit`, `ProgramStability`, `AdjointProgram`, `AdjointStability`, `ProgramPOVM`, `EffectProducts`, `CopyPOVM`, `CopyPadding`, `AdaptivePOVM`, `StoppingPOVM`, `StoppingReadout`, `MeasuredCircuit`, `PortWord`, `PortCompilation`, `PortReindex`, and `PortRelabel`) together with `Qatlib.Concepts.Linear.Access.Lcu.SelectProduct` and `Qatlib.Concepts.Linear.Access.Lcu.PortSelection`, covering decoded pure-state query programs with operator-error-to-total-variation stability bounds for forward and bidirectional unitary oracles, input POVM pullbacks, sequential and adaptive finite-copy stopping measurements with exact copy-count charging, isometric-input mixed-state measured circuits, and multi-port priced word compilation with register reindexing, port relabeling, and coherent `SELECT` multiplexing.
* **Concepts — Bell readout, pure-branch conditioning, and ordinary-copy operations**:
  Add `Qatlib.Concepts.Information.States.BellSampling.Readout` (two-register Bell readout circuit with real `Z^z X^x` Pauli overlap probability law on pairs of identical pure states) and `Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.{CopyRegisters,CopyOperations,PureBranchDistance}` (ordinary-copy register splitting, prefix padding, causal stopping operations, and trace-distance and success-probability bounds for conditioned pure branches from scaled vector approximations).
* **Concepts — Counted amplitude amplification and reset-and-discard simulation**:
  Add `Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.{CountedPower,CountedEvent,AverageSuccess,CompiledEvent}`, `Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedRotation`, `Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.AdjointInstructions`, and `Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.{UnitaryBlockDiscardBound,CountedSegment}`, covering counted amplitude amplification powers with endpoint-inclusive Born laws, the uniform random-power `1/4` success lower bound whenever `m * sqrt(a) ≥ 1`, priced compilation preserving the conditional output state up to a global phase, and trace-norm accumulation for heterogeneous reset-and-discard oblivious amplification segments.
* **Concepts — Matrix concentration, simultaneous medians, and elementary gate routing**:
  Add `Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.{MedianConfidence,TraceExponential,BoundedTraceStep}` (simultaneous median-of-means confidence bounds across correlated estimators on shared independent records, conditional Golden–Thompson trace-exponential bounds, symmetric-spectrum operator-norm detection, and Gaussian matrix MGF bounds for centered bounded Hermitian increments) along with lightweight routing leaves `Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.RegisterCZ`, `Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.ClusterCompile.CnotConjugation`, and `Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.ElementaryCommutation`.
* **Tooling — Call Card retrieval, bilingual scope notes, and interface hygiene checks**:
  Expand `scripts/staging_call_card.py` with 7-field Call Cards, curated bilingual usage notes (`scripts/call_card_notes/{base-uses,wave-uses}.txt`), errata linking, incremental overlay refresh, and Lean consumer verification (`--lean-check`); add `scripts/check_interface_hygiene.py` and updated script guides in `scripts/README.md` and `scripts/README.en.md`.

### Changed

* **Thin-leaf extractions preserving existing imports and declaration identities**:
  Factor reusable definitions and theorems out of `UniversalLocalCompilationAux`, `LocalClusterNetworkCore`, `CountGateMergers`, `QueryCircuit`, `PreparedAmplitudeAmplification`, `CopyBudgetPadding`, `MixedFidelity`, `BatchMedianConfidence`, and `FiniteMatrixTail` into the corresponding lightweight leaves while re-exporting them through the existing modules and preserving declaration names.
* **Version pairing**:
  Qatlib and Metadata advance to `v2026.12.15` on Lean 4.35.0.

---

## [2026-12-19.2] — Thin Pauli, rotation, carrier-bridge, depolarizing, partial-trace, dilation, and Frobenius interfaces

### Added

* **Foundations — Thin single-qubit Pauli, rotation, carrier-bridge, depolarizing, partial-trace, dilation, and Frobenius leaves (`Q ≤ 3, P = 0`).**
  Add eight lightweight Foundations modules:
  - `Qatlib.Foundations.Information.States.PureStateMath.BitCarriers` (`Bool ≃ Fin 2 ≃ ZMod 2` equivalences and algebra-preserving `reindexMatrix` bridges);
  - `Qatlib.Foundations.Information.States.PureStateMath.QubitPauli` (complex `Fin 2` and ring-polymorphic `Bool` Pauli/Hadamard algebra, exact Pauli twirling, Z-dephasing, Hadamard Euler rule, 2×2 PSD Bloch bound, and ring-polymorphic Clifford+T entry closure);
  - `Qatlib.Foundations.Information.States.PureStateMath.QubitPauliBridge` (bridge to `PureStateMath.Qubit`);
  - `Qatlib.Foundations.Information.States.PureStateMath.QubitRotations` (polymorphic involutory-generator rotations `involRot`, Clifford conjugation laws, exact analytic parameter-shift derivative rules, single-qubit `rotX`/`rotY`/`rotZ`, and quarter-turn / Hadamard conjugation);
  - `Qatlib.Foundations.Information.Channels.ChannelTheory.Depolarizing` (polymorphic discrete `d`-level depolarizing channel, projector overlap, and Bloch contraction);
  - `Qatlib.Foundations.Information.States.PureStateMath.PolymorphicPartialTrace` (polymorphic partial trace on `C × X`, deferred measurement, Choi–Jamiołkowski fidelity, and pure Kraus expectation);
  - `Qatlib.Foundations.Operator.Norms.OperatorErrors.HermitianDilation` (polymorphic block-off-diagonal Hermitian dilation and unitary/norm-preserving laws);
  - `Qatlib.Foundations.Operator.Norms.OperatorErrors.FrobeniusUnitary` (polymorphic Frobenius unitary invariance, product telescoping bounds, commutative-ring orthogonal trace invariance, and real orthogonal Frobenius invariance).
* **Tooling — Fast local Call Card indexer (`scripts/staging_call_card.py`).**
  Add incremental declaration-card search tooling reporting transitive Qatlib/Physlib import counts and carrier signatures.
* **Version pairing.** Qatlib advances to `v2026.12.14` on Lean 4.35.0. Existing declaration names in unrelated modules remain unchanged.

---

## [2026-12-19] — Lightweight CNOT, reflection count, bit-flip, and tensor compression interfaces

### Added

* **Concepts — CNOT words, reflection counts, bit-flip channel, and tensor compression.**
  Add eight lightweight modules for executable CNOT words (`WordExecution`,
  `Control`, `Parity`, `Cost`, and `Compatibility`), reflection gate counting
  (`Qatlib.Concepts.Execution.Cost.Reflection.Counts`), single-qubit bit-flip
  mixtures (`Qatlib.Concepts.Information.Channels.BitFlip.Mixture`), and
  rectangular Kronecker compression
  (`Qatlib.Concepts.Linear.Access.Compression.TensorProduct`).
* **Version pairing.** Qatlib and Metadata share the tag `v2026.12.13` on Lean
  4.35.0. Existing declaration names in unrelated modules remain unchanged.

---

## [2026-12-16.3] — Move specialist papers to domain libraries

### Added

* **Catalogue.** Previous paper links resolve to the domain library and its
  tagged record, including renamed claims, findings and theorem references.
  The catalogue preserves prior reviews and distinguishes historical sources.

### Changed

* **Papers.** Fourteen independent libraries take responsibility for 548
  records, including 29 with an existing domain entry. The core catalogue
  retains 545 matches to the Quantum Algorithm Zoo bibliography and flags
  13 unresolved identities separately. Shared mathematics remains open to
  contributions from any source.
* **Build scope.** The aggregate drops 3,791 paper modules and now covers
  10,947 leaves. Fifty-four paper modules remain at their previous paths
  because other proofs or published evidence depend on them.
* **Version pairing.** Qatlib and Metadata share the tag `v2026.12.12` on Lean
  4.35.0. See the [transfer map](scripts/site/paper-transfers.json) for
  repository and paper IDs. Select a single domain package when required.

### Fixed

* **Navigation.** Former core citations retain their destination across
  libraries, including two paper IDs renamed at the destination.
* **CI.** Bound checkout time separately from the Lean build and audit.
  Direct downloads reuse TLS connections across signed cache archives.
  The verifier still checks every archive against its approved digest.

## [2026-12-16.2] — Shared mathematical interfaces across paper libraries

### Added

* **Foundations — operators and finite registers.** Import the unitary
  compactness, spectral decomposition, matrix exponential and SWAP readout
  results directly from the corresponding mathematical topic.
* **Concepts — query and simulation methods.** Reusable modules cover
  adaptive response trees, Fourier sampling, fixed-point amplitude
  amplification, spin-chain couplings and matrix logarithm estimates.
* **Papers — Hamming distance.** A separate compactness argument establishes
  attainment for the finite readout problem.

### Changed

* **Imports.** Twenty-six cross-paper imports now use shared results.
  Existing declaration names and compatibility imports are preserved.
  The 35 new shared modules belong to 13 mathematical units.
* **Metadata.** The companion catalogue uses the same `v2026.12.11`
  version and retains schema v4. The library uses Lean 4.35.0.

### Fixed

* **Phase-oracle proofs.** The gradient construction now opens the
  measurement namespace explicitly after narrowing its imports.

---

## [2026-12-16] — Shared bit-flip channel and optional Gibbs certificates

### Changed

* **Bit-flip channel.** The single-qubit mixture and Pauli X matrix now live
  in `Qatlib.Foundations.Information.Channels.ChannelTheory.BitFlip`.
  Import that module for `bitFlip` and `flipGate`. Both fully qualified names
  remain unchanged. The battery-specific `BitFlipLedger` module continues to
  export them.
* **Gibbs finite models.** The 213 modules under
  `Qatlib.Papers.GibbsSampl26.FiniteModels` moved to
  [Qatlib certificates](https://github.com/quantum-atlas-ai/qatlib-certificates).
  Their module names and declaration names are preserved there. For the
  signed outputs, select `gibbs` in the manual workflow. Select `gibbs-source`
  for an explicit source rebuild. The three main result modules and their
  shared mathematics remain in Qatlib.
* **Paired releases.** Qatlib and Metadata share the calendar version
  `v2026.12.10` for this snapshot. Metadata keeps schema v4.

---

## [2026-12-15] — Mathematical module paths and exact imports

[Qatlib v2026.12.9](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.9) pairs with [Metadata v4.0.6](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v4.0.6).

### Added

* **Import guide.** The [module map](docs/module-moves.tsv) pairs each of
  the 5,782 former shared module paths with its new import. For example,
  `Qatlib.Concepts.Circuit.Words.CircuitLang.WirePerm` supplies the wire
  permutation API under its existing Lean namespace.
* **Build a selected result.** Use `lake exe get_cache --plan` with one or
  more module names to inspect their dependencies. Choose `--source` to
  compile the selected Qatlib sources or `--only` to require cached outputs.
  The same source mode accepts `Qatlib` for a complete library build.

### Changed

* **Foundations and Concepts.** The 617 foundational modules and 5,165
  concept modules are grouped by mathematical area, topic and object.
  More specific paths identify individual operations and properties.
  Update import lines using the map. Existing fully qualified declaration
  names, namespaces and paper identifiers remain valid.
* **Version selection.** The library now records a calendar version and a
  corresponding snapshot tag. Pin the snapshot or its full commit for a
  reproducible project. The toolchain remains Lean 4.35.0.

### Fixed

* **Cache preparation.** At the root of a Qatlib checkout, the standard
  `lake exe cache get` command now runs Mathlib's cache client and then
  prepares the Physlib and Qatlib caches. This also serves automated
  builders that follow the command with `lake build`. The default build
  still covers the full library.

## [2026-12-12] — Quantum Query Protocols, Circuit Semantics, and Resource Bounds

### Added

* **Concepts — Phase sensitivity at width zero.** Show that the only legal
  empty-register program in two gate languages is the empty word. Its
  squared basis-vector error against the unitary scalar −1 is four. This
  rules out uniform synthesis over all widths for the specified vector
  error, leaving positive widths and phase-insensitive metrics open.
* **Papers — Query algorithms.** Verify the coherent forward and reverse
  branches of folded Forrelation, with ⌈k/2⌉ addressed phase queries and
  a controlled-gate bound for positive sizes. Derive the output law of
  one-query Fourier Sampling. Formalize phase kickback for additive cut
  queries, exact hidden shifts with a bent dual oracle, and an ideal
  order-finding primality test with independent trials.
* **Papers — Simulation and optimization.** Prove product identities for
  symmetric evolution and THRIFT words, on-grid phase readout, and a
  randomized selector trace for independently sampled unitary branches.
  Account for parity mixer layers, graph-coloring supports and phase
  gates under the specified edge schedules.
* **Papers — Measurement and estimation.** Construct Pauli measurement
  effects, normalize Choi-state records for given fragment channels, and
  verify inverse-flag readouts with exact spectral labels. Derive copy,
  setting, storage and evaluation counts in the respective source models.
* **Papers — Optical normalization.** Evaluate the empty-sector spectral
  tail and integrated density error with a free prefactor. The discrepancy
  is its absolute deviation from one. The example illustrates why the
  normalized Haar density assumption matters.

### Changed

* The bilingual paper directory shows mathematics, asymptotic complexity,
  circuits and resources in the same order as each paper page. Readers can
  filter by both dimension and grade and inspect the scope of the evidence.

### Fixed

* State the row-sum and marked-sum hypotheses directly in the documentation
  for the flat-unitary amplification ratio.

* Align the paper intake guidance and static summaries with the four
  paper-level assessments and the linked theorem evidence.

## [2026-12-10] — Graph Queries, Decoding, and Randomized Simulation

### Added

* **Papers — Graph queries.** Add coherent cut-product and degree queries,
  finite center-sampling bounds, minimum-cut survival under uniform star
  contraction, and query accounting for the two degree regimes.
* **Papers — Surface-code decoding.** Formalize half-edge syndrome
  validation, leaf elimination, logical correction for pure erasures,
  and the mixed-distance minimum-weight benchmark. Count support writes
  and weighted parent-pointer operations.
* **Papers — Quantum LDPC decoding.** Formalize dense binary elimination,
  ordered-statistics trial search, BP postprocessing, and the encoded
  dimension of generalized bicycle codes.
* **Papers — Randomized simulation and kicked dynamics.** Add finite
  qDRIFT conjugation, conditioned integer interpolation, geometric bias
  and a counted measurement budget. Verify the finite cutoff pulse word
  for the kicked Kerr oscillator.

---

## [2026-12-09.2] — Purity Estimation and Quantum Algorithm Circuits

### Added

* **Papers — Purification-assisted estimation.** Formalize the single-copy
  adaptive purity lower bound for rank-at-most-two inputs with dimension at
  least four, together with the finite Haar likelihood comparison. Add
  measured small-register purity and cooling, flag-conditioned observable
  readout, and an environment-only Choi purity estimator.
* **Papers — Time-dependent simulation.** Formalize discrete-clock Fourier
  evolution, a finite Gaussian cutoff estimate, joint block encodings, and
  a counted simulation word under the stated oracle and scaling hypotheses.
* **Papers — Quantum algorithm readouts.** Add the measured dynamic-programming
  instruction and partial-reflection words, finite-field phase tests and
  basis readout, and measured projector-rank and persistent Betti estimates
  under the stated gap and resource promises.

### Changed

* Verification receipt publication uses a shallow checkout at the required
  revision before verifying the signed evidence and cache mapping.

---

## [2026-12-09] — Single-Library Verification and Randomized Measurement Results

### Added

* **Papers — Randomized measurement and classical shadows.** Extend 28 paper
  developments, including fermionic and gauge-invariant shadows, projected and
  Bayesian reconstruction, time averaging, entanglement witnesses, and
  randomized-measurement applications. These results have their precise model
  assumptions and limits; they do not assert unconditional paper-level bounds.
* **Concepts — Dissipative evolution.** Add the Pauli normalization and positive
  gap examples as reusable public mathematics, and show that the additional
  same-jump KMS normal-form hypotheses force a vanishing generator. These
  clarifications extend the normalization contribution in the preceding release.
* **Research portal.** Add compact section navigation, four-dimensional
  coverage cards, and clearer Claim, Supp Result, theorem statement and Note
  presentation while preserving the existing Qatlib design.

### Changed

* Use one mathematical Lake library, `Qatlib`. Keep strict build and lint,
  an independent transitive axiom audit, and a separate fresh-kernel replay
  workflow. Standalone reusable mathematics belongs in the library rather than
  a permanent consumer-test library.
* Read paper, Unit and theorem data from the exact paired Metadata release.
  Contributor proposals require a fixed complete original and its supplements,
  and exact compiled statement evidence; the Metadata repository is the
  authority for the catalogue and bibliography.

---

## [2026-12-08.2] — KMS/GKSL Normalization for Tracial Models

### Added

* **Concepts — Dissipative evolution.** Make the same-jump normalization
  convention explicit, with Lean identities and Pauli examples for
  tracial KMS/GKSL generators under the stated normal-form assumptions.

### Changed

* Acknowledge Thomas J. Wang's contribution in the English and Chinese
  project READMEs.

---

## [2026-12-08] — Expanded Quantum Formalizations and Theorem-Centred Metadata

### Added

* **Foundations — Spectral forms, operators, matrices, and probability.** Add
  reusable lemmas for symmetric congruence, Hilbert-space estimates, operator
  bounds, finite sums, matrix algebra, channels, and semidefinite duality.
* **Concepts — Quantum measurements, group algorithms, and circuit models.**
  Expand real-valued measurement and channel laws, supported pretty-good
  measurements for semidirect hidden-subgroup models, finite sampling,
  dissipative evolution, query models, circuit export, graph algorithms,
  coding, and approximation. Interface lemmas state the access assumptions
  explicitly.
* **Papers — Adiabatic evolution and quantum query complexity.** Extend the
  formalizations of clock Hamiltonians and spectral-gap estimates, finite
  Abelian stabilizer and hidden-shift constructions, inverse-amplitude access
  models, Boolean influence and approximation, and adversary semidefinite
  bounds. The additions include conditional results with their precise model
  assumptions and supporting lemmas, rather than assertions of unrestricted
  algorithmic equivalence.
* **Papers — Measurement, simulation, and computation.** Extend finite
  randomized-measurement models, matrix and dynamical constructions, graph
  search, matching, distinctness, ground-state estimates, and quantum
  polynomial transformations.
* **Verification and discovery.** Add regression modules for promoted
  developments and a theorem-centred reader that links source claims and
  supplemental mathematical results to importable Lean declarations.

### Changed

* **Metadata and documentation.** Paper and Unit pages are rendered from a
  separately versioned, immutable Metadata release paired with the exact
  library revision. Paper-level mathematical, asymptotic, circuit, and
  resource coverage remain distinct from verified Lean statements. The
  reader supports claim and supplemental-result navigation, source
  identifiers, and on-demand display of full declaration statements.
* **Release reproducibility.** Public documentation publication is gated on
  an exact data/code pair, with deterministic indexes and verifiable release
  receipts. Large theorem inventories use deterministic shards.

### Fixed

* Modernize promoted proofs and explicit section-variable scopes for the
  current Lean toolchain, retaining strict compilation and kernel checks.

## [2026-12-04] — Reproducible Paper and API Documentation

### Changed

* **Paper catalogue.** The documentation release manifest records the version and checksum of its bibliography. Updates to paper metadata can reuse the existing Lean API and previously parsed source modules.
* **API documentation.** Source links point to the public revision used to build the declarations. Interrupted analysis can resume from its checked database and module markers.
* **Verification.** A manual kernel replay can select one released module and its imports. Scheduled runs continue to replay the complete library.
* **Binary cache.** Builds record the tested Git tree and the checksum of the compiled output mapping. The publisher reads back the mapping before updating the revision and input indexes.
* **Contributing.** The paper intake guide explains how to complete an assigned draft proof and validate a submission with multiple Lean files.

## [2026-12-03] — Finite Quantum Models, Lattice Tools, and Paper Discovery

### Added

* **Foundations — Finite certificates and discrete dynamics.** Add bounds for
  integer energies, weighted finite sums, rational polynomial windows and
  branch covariance, alongside iteration, directed-walk and matrix-power
  identities.
* **Concepts — Lattice geometry, readout, and probability.** Bound the size of
  finite open-cube shells and construct length-minimizing coordinate paths with
  no repeated vertices. Add finite Gaussian preparation bounds, normalized
  target precision, calibrated overlaps, the Choi-rank equality for readout
  Kraus columns, and small-deviation bounds for finite Hermitian matrix laws.
* **Papers — Hidden shifts and randomized measurements.** Formalize finite
  hidden-shift query preparation, Fourier output probabilities and the
  pretty-good measurement on the supported frequency blocks. For independent
  local Pauli measurements, verify a simultaneous trace-norm confidence bound
  over bounded-size subsystems. Add real randomized-measurement results and a
  Schmidt-number witness, plus polynomial divergence proxies and a finite
  two-mode coherence result.
* **Verification and paper discovery.** Add strict regression modules and a
  paper explorer that links source records to concepts and Lean declarations.
  Contributor guidance now includes a reproducible paper-selection and
  registration workflow.

### Changed

* **Explicit proof imports.** State direct tactic and lemma dependencies
  across Foundations, Concepts, Papers and verification modules.

### Fixed

* **Documentation links.** Verify the estimator link used by the
  state-testing documentation when assembling the portal.

## [2026-11-30] — Finite Quantum Models, Algorithms, and Proof Coverage

### Added

* **Foundations — Finite registers, algebra, and analysis**: Add 102 leaf
  modules and 916 named theorems. The new results cover finite registers and
  oracle words, probability and convexity, and matrix, dyadic, and operator
  estimates. For finite fields, prove the frequency-change law for Gauss sums
  at nonzero frequencies and the square-root magnitude when both characters
  are nontrivial. The additive character on a prime field and its pullback
  along the absolute trace on an extension field are primitive.
* **Concepts — Query interfaces, error bounds, and quantum dynamics**: Add 180
  leaf modules, 1,411 named theorems, and two named lemmas. Extend finite
  query and walk interfaces, interference readout, probability bounds,
  dissipative tensor lifts, and signed readout for QRAM under the corresponding
  sampling and calibration assumptions. Add snapshot Gram identities for
  dynamic mode decomposition, space-bounded Chebyshev inversion estimates,
  and coherent letter-query interfaces.
* **Papers — Formalization coverage**: Add 564 leaf modules and update one
  existing module, for a net gain of 3,973 named theorems and 16 named lemmas.
  The 99 new paper directories contribute 121 leaf modules, and 347 existing
  paper directories receive 442. One additional leaf module sits directly
  under `Qatlib/Papers`. The additions include Lean 4 theorems on specific
  claims and model boundaries from 18 historical papers outside the Quantum
  Algorithm Zoo, expanded formalizations of 78 works cataloged by the Zoo,
  and further developments across 27 papers.
* **Papers — Quantum algorithms, walks, and query complexity**: Extend finite
  search, hidden-subgroup sampling, query schedules, graph reductions, and
  walk formalizations. New examples include finite Hadamard walks, exact
  length tests and longest-common-substring reductions, and resource counts
  for reversible query schedules. Bounds use the query and cost conventions
  of their respective models.
* **Papers — Hamiltonian simulation, differential equations, and dynamics**:
  Extend finite evolution-word accounting, spectral and error estimates,
  tensor and Carleman reductions, and dissipative channels. Formalize an
  isolated two-orbital hopping term and its paired exponential. For finite
  dissipative channels, prove convex-mixture identities under the stated
  nonnegativity and normalization assumptions.
* **Papers — Quantum information, circuits, and verification**: Add
  finite-dimensional measurement and channel identities, phase-oracle density
  checks, and syndrome calculations for a fixed five-qubit code and circuit
  convention. Extend the state-testing formalization with a Lüders channel
  and finite trace identities for moment expressions.
* **Papers — Learning, optimization, data access, and cryptography**: Extend
  finite learning models, ridge-regularized systems, and short discrete-log
  recovery regions. In `FeistelDist10`, prove the exact Simon collision
  promise and the uniform sampling law on the period annihilator for the
  projected label of a three-round Feistel oracle with an injective second
  round. Two calls to the full forward XOR oracle compute the projected
  label and restore the scratch register.
  For Crawford et al.'s finite cyclic replica model, show that the transfer
  and Ising weights differ by a path-independent factor for a positive
  transverse parameter, and hence define the same normalized distribution.
* **Papers — Algebra, mathematical physics, and other models**: Add
  finite-cell cellular automaton witnesses, signed adjacent fermionic
  exchange identities, and results on finite Fourier and group models.
* **Verification and bibliography**: Add 912 consumer test modules, bringing
  the total to 1,083, and add 208 bibliography keys. The tests exercise
  public interfaces for finite-field Gauss sums, phase-oracle density
  operators, reversible label queries, and finite state-testing examples.

### Changed

* **Paper records and bibliography**: Cite Crawford, Levit, Ghadermarzy,
  Oberoi, and Ronagh's *Reinforcement Learning Using Quantum Boltzmann
  Machines* under its 2018 journal title and DOI
  `10.26421/qic18.1-2-3`. Retain the arXiv identifier and the version cited by
  the finite-replica formalization.
* **Documentation and package discovery**: Update Lake discovery keywords
  and describe the direct Physlib dependency in the English and Chinese
  READMEs and documentation portal.

### Fixed

* **Papers — State testing**: Use the dimension of the symmetric subspace
  as the multiplier in the pointwise Hayashi outcome weight. For the
  two-qubit all-zero projector and matching outcome the weight is three.
  Define the affine estimator on one register and prove that, at copy
  count `n = m + 1`, it maps the explicit Hayashi first-moment expression
  to the one-register marginal. Link the older affine auxiliary on the
  `n`-copy matrix space to this one-register map.
* **Papers — Quantum-walk compression**: Exhibit a two-level
  negative-diagonal example in which the printed lift changes the Gram
  operator. Prove the spectral recovery identity for a scalar-shift
  construction in the same finite model.

---

## [2026-11-25] — Quantum Algorithms, QRAM, and Mathematical Physics

### Added

* **Foundations — Finite registers, query words, and data storage**: Add 5 leaf
  modules and 31 theorems covering affine spectral conjugation, sequential and
  iterated oracle words, unitary products, swap-readout branch weights, and
  squared-norm tree storage. Connect oracle-word composition on finite registers
  to ordered state evolution and additive query counts.
* **Concepts — Probability bounds, query interfaces, and qudit teleportation**:
  Add 7 leaf modules covering finite-distribution Hellinger transport, one-shot
  Chebyshev bounds, median confidence, and query confidence amplification and
  state error, as well as finite-character Fourier and compact-message
  constructions for qudit teleportation.
* **Concepts — QRAM access and signed readout**: Add 19 leaf modules for word
  lookup, controlled amplitude preparation, unitary preparation, and
  matrix-product access. Establish signed-readout results for heralded
  interference, Born-frequency stability, embedded references, calibration,
  retry, and adaptive transcripts under the corresponding sampling and
  calibration hypotheses. Across both topics, Concepts gains 185 theorems.
* **Papers — Formalization coverage**: Add 571 leaf modules and update 17
  existing modules, for a net gain of 3,742 theorems and 63 lemmas. The new
  `NonlinearSDE26`, `QCNN20`, and `QFVMChen22` directories contribute 50
  modules, while the remaining 521 new modules extend 187 existing paper
  directories; the 17 updated modules span 12 existing paper directories, two of
  which also receive new modules.
* **Papers — Quantum algorithms and query complexity**: Extend formalizations of
  amplitude estimation, quantum walks, hidden subgroup algorithms, query lower
  bounds, Hamiltonian simulation, and state preparation. QRAM applications cover
  threshold sampling for recommendation systems, convolution and gradient
  interfaces for quantum convolutional networks, and signed writeback and sparse
  residual updates for finite-volume solvers. Starting from a consistent
  snapshot, the finite-volume regression proves that the modeled sparse
  correction preserves agreement between physical variables and residuals.
* **Papers — Spectral gaps and product formulas**: Derive the quantitative
  black-box gap bound from the normalized SEARCH lower bound, a constant
  implementation budget, positive gaps, and the assumed half-square-root
  amplification lower bound. A separate one-sparse stoquastic diagonal family
  has marked eigenvalue zero and unmarked eigenvalue `1/M` in positive
  dimension `M`, giving a spectral gap when `M >= 2`. Bound the rounded
  segment count of a nonempty recursive Suzuki word by 20 times its Eq. (5)
  factor, and bound its term count by multiplying by the terms per segment.
  The bounds assume positive time and error tolerance, `beta >= 1`, an Eq. (5)
  factor of at least one, and domination of the commutator certificate at the
  matched order. Prove that the
  coupled-oscillator term count divided by `(m')^alpha` tends to zero as `m'`
  tends to infinity for `alpha > 0`, `M >= 1`, `t >= 0`, and `epsilon > 0`.
  The coupled-oscillator count uses the modeled optimal Suzuki order.
* **Papers — Causal processes and unambiguous measurements**: Establish
  fixed-point identities for the three explicit twirl operators, a `z = 0`
  boundary-value bound on the first-quadrant unit circle for the reduced
  objective, and block-trace normalization and certificate-coefficient
  inequalities in the range `0 < epsilon < 1`. For
  unambiguous measurements, prove spike dual feasibility for the average score
  and compute the squared Fourier overlap of the basis vectors for a full-rank
  parity-check matrix and an arbitrary coset section.
* **Papers — Nonlinear dynamics and field geometry**: Establish a
  coordinate supremum-norm bound on the first omitted Carleman block in positive
  dimension, together with its pointwise bound along each realized trajectory.
  Control the superfluid centerline self-writhe contribution
  under integrability and nonzero total circulation, including signed
  circulation bounds. For knotted light, connect finite nonzero fibers to the
  corresponding oriented pole circle with a Gauss linking number of one on
  every time slice. The magnetic and electric zero fibers separately
  compactify to circles, with separate homeomorphisms for the two fields.
* **Verification**: Add 20 strict consumer modules covering spectral-gap
  contracts, sparse Hamiltonian simulation, fluid and field geometry, and QRAM
  applications. QRAM checks verify preservation of untouched sparse entries,
  zero amplitude on unoccupied branches, consistency across aliased patch-memory
  slots, and consistency after a sparse finite-volume update.
* **Bibliography**: Add six references covering double-bracket quantum
  algorithms, knotted Maxwell fields, precision in quantum unstructured search,
  QRAM recommendation systems, quantum convolutional networks, and finite-volume
  quantum algorithms.

* **Documentation portal**: The portal opens in Simplified Chinese at the site
  root and in English at `/en/`, with a language menu on both sites. The API
  reference loads its declaration index on demand, and paper pages support an
  optional coverage overlay. Both portal homepages and repository READMEs link
  directly to the interactive theorem dependency explorer. It shows references
  from elaborated Lean theorem types and proof terms in a 2D nebula and layered
  3D star fields.

### Changed

* **Theorem documentation**: Expand examples and clarify hypotheses across eight
  existing modules covering classical median-of-means, the polynomial method,
  coherent classification, product-formula precision, Hadamard readout, query
  budgeting, pure-state leakage, and state-error transport.
* **Branding and navigation**: Refresh the Qatlib emblem and wordmark across
  the READMEs and portal, with adaptive favicons for light and dark themes.
* **Build configuration**: Require `lakefile.toml` as the root Lake configuration
  and check it before invoking Lake in CI.

### Fixed

* **Double-bracket approximation**: Record the sign of the commutator generated
  by the ordered product of four short evolutions of finite Hermitian matrices,
  with the resulting operator-norm remainder bound proportional to `s^(3/2)` for
  `0 <= s <= 1`.
* **Build and documentation workflows**: Use both paths of a rename to decide
  when Lean checks are required, including moves into or out of the consumer
  tests directory. Keep the Docs trigger aligned with Build and use HTTP/1.1
  for documentation snapshot downloads.
* **Source lint and browsing**: Mask string literals when checking forbidden
  source tokens and recognize unsafe declaration modifiers after attributes or
  doc comments. Resolve multiline declaration headers and quoted Lean module
  components in source browsing and module links.

## [2026-11-23] — Quantum Algorithms, Spectral Bounds, and Verification

### Added

* **Papers — Spectral gaps, evolution, and matrix estimates**: Develop the doubled-register
  construction for spectral-gap amplification, its reflection simulation, and finite
  examples for reversible-chain gaps and graph estimates. Decompose a Hermitian matrix
  with at most `d` nonzero entries per column into `d²` matrices with at most one nonzero
  entry per row and column. For a nonempty family of finite Hermitian matrices whose L²
  operator norms have positive sum, shift each matrix by its norm times the identity to
  make it positive semidefinite. Shifting the absolute energy cutoff by the sum of the
  norms preserves the low-energy projector. Additional results cover finite Dyson and
  Trotter error estimates, LCU simulation, and polynomial singular-value responses. For
  two contractions of the same nonempty rectangular shape, bound the change in the even
  or odd real polynomial response using the printed logarithmic factor and the
  polynomial's explicit coefficient modulus.
* **Papers — Search, walks, and query complexity**: Formalize executable Fourier-register
  queries for element distinctness, finite collision packing and isolation estimates,
  and the two-vector Euclidean decomposition under the stated orthonormality assumptions.
  Prove exact sign-iterate norms for unitary inputs to quantum counting. In the
  rotation-plane model for matrix commutativity testing, bound the average squared
  deviation by `48 / 25` from below for normalized plane weights, angles in `(0, π/2]`,
  and averaging length `T ≥ 100 * sum (ν_j² / θ_j)`. For a flat unitary of dimension
  `2^n` with a nonempty proper marked set, give amplitude and probability ratios in a
  row with zero total sum and nonzero marked sum. Other developments cover finite hidden-shift
  and dihedral sieve models, ordered-list learning, graph learning, and polynomial query bounds.
* **Papers — Quantum information, codes, and measurements**: Establish the Bravyi–Kitaev
  edge algebra on indexed simple graphs, with anticommutation at exactly one shared
  endpoint and commutation for disjoint edges. For finite density matrices and an effect,
  bound the change in its expectation by half the trace norm of the state difference,
  and prove contraction under partial trace. Formalize the algebraic identity for a
  conditional estimator's second moment in Lemma 3.12 of the state-testing paper, with
  separate one- and two-register marginals. Prove the dimension factor in equation (3.35)
  by tracing out the pair of purifying registers from a two-copy SWAP expression.
  Extend examples and estimates for classical shadows, pure-state entropy, local
  tomography, and spectral measurements.
* **Papers — Statistical models, Hamiltonian constructions, and counterexamples**:
  Extend finite Gibbs and random-compiler models, QAOA and low-energy estimates,
  and the reductions for Potts partition functions. Under the adjoint-square identity
  `Aᴴ A = d • 1` on a nonempty finite space with `d > 0`, certify the exact L² operator
  norm `sqrt d` of the Potts cup operator. For Schrödingerization, construct the
  error-function initialization and prove the approximation in Theorem 4.1 (H2) with
  absolute error at most `ε / 2` on `p ≥ 1/2` for `0 < ε ≤ 1`. Exhibit a four-cycle with
  weight `π / 12` and evolution parameter `γ = 2` that violates the unrestricted selected-edge
  derivative estimate, and prove the corrected direct-edge bound for `0 ≤ γ ≤ 1`. The
  one-dimensional centroid witness gives a value of `2` in the printed formula, with
  the Frobenius-normalized probability equal to `1`. Recovering the static expectation
  in the spectral-measurement model requires a nonzero scalar response.
* **Paper coverage**: Add 234 library modules and a net 1,690 theorem and lemma declarations
  across 98 paper directories. Five directories are new (`DihHSPSieve03`, `LogConcave22`,
  `QAOAWeighted24`, `QTriangle03`, and `QWalkAmbainis03`), with nine new modules. The other
  225 new modules extend existing paper directories.
  Existing paper directories with new or revised library sources are
  `AbelianStabil95`, `AmpEstBrass00`, `AmpTransform14`, `AnyCircuit08`, `BKFermion17`,
  `BQPMixSparse06`, `BeyondCircuit08`, `BlackBoxHam09`, `ClassShadows20`, `CollisionLB26`,
  `CommGibbsSamp14`, `CommutLCHS26`, `CommuteTest05`, `ContDiscWalk08`, `DecisionTrees97`,
  `DenseOutSim26`, `DiracEquation16`, `DistTesting09`, `DistinctLB26`, `DysonSeries22`,
  `ElemGates95`, `ExactSimon97`, `ExpCongruence08`, `GaussSumEst02`, `GraphConnect03`,
  `HamLCUSim12`, `HiddenTransl02`, `HittingTimes08`, `KhovanovHom25`, `LearnGraphDis12`,
  `LinearOptics10`, `LowEnergyProd24`, `LowRankMatrix19`, `MCMontanaro15`, `MatProdVerify04`,
  `MonteCarloInt20`, `NegWeights06`, `NestedQWalk12`, `NilpotentHSP07`, `NoGlobalSym14`,
  `NoisyCircuit22`, `NonlinearDE20`, `OrderedList07`, `OrderedSearch25`, `OverlapGapGoh26`,
  `ParabolicPDE24`, `PhaseEst07`, `PolyMethod01`, `PottsPartEval07`, `PottsTutte07`,
  `ProdFormSpec21`, `QAOAScaling23`, `QAOASupremacy16`, `QActiveLearn14`, `QChemistry14`,
  `QComplexity97`, `QCounting98`, `QCryptanal15`, `QGradient20`, `QLSStatePrep24`,
  `QLinearSys15`, `QMonteCarlo22`, `QPCAAssume18`, `QQueryGraph04`, `QSDPsolver17`,
  `QSearchBoyer98`, `QShannonWilde11`, `QSingValue19`, `QTopEigenvec24`, `QWalkGraphs00`,
  `QWalkSpectra04`, `QuantumSVM13`, `Qubitization19`, `RandCompiler19`, `ReadManyQry11`,
  `RydbergMaxCut26`, `Schrodinger25`, `ShadowTomog26`, `SpacetimeLB26`, `SparseHam05`,
  `SparseNetwork13`, `SpectralGap11`, `SpectralMeas17`, `SpinFreeSim13`, `StateConvLee10`,
  `StateTesting26`, `ThermalRate98`, `TrotterError19`, `TruncTaylor14`, `UniversalWalk12`,
  `VarTimeAmpAmp10`, `WalkSearch06`, `WeightEnum07`.
* **Consumer verification and references**: Add 108 consumer modules and extend one
  existing consumer, including concrete Fourier queries, Potts reductions, universal
  walk phases, fault propagation and decoding, and public-root imports. Add six
  bibliography entries and index the promoted paper sources.

### Changed

* **Documentation portal**: Guide readers through the code, recovery, and syndrome-circuit
  layers of quantum error correction. Improve source navigation by recognizing public
  imports, dotted Lean scopes, and nested strings when extracting source information.
* **Build selection**: Treat verification source edits as build inputs for both pull
  requests and main-branch changes. Route documentation generation through the resulting
  build for changes involving verification sources.

### Fixed

* **Public exports and kernel auditing**: Require explicit `public import` declarations
  in `Qatlib.lean` and verify root imports from ordinary modules. Check import headers with
  Lean's parser and audit private declarations and every verification module for
  unsupported transitive axioms, including modules outside the verification aggregate.
* **Quantum walk and phase-estimation domains**: Define the graph walk's time predicates
  using computational-basis inputs and use the paper's full ℓ¹ distance for mixing.
  Permit arbitrary constant Fourier coefficients in the phase-estimation optimality
  theorems, including the standard periodic variance cost.
* **Norm conventions and coding examples**: Use vector Euclidean norms and induced L²
  operator norms in linear-system, semidefinite-programming, and spectral contracts
  where required by the statements. Instantiate propagated repetition-code decoding and
  certify both bounds for exact Steane distance three in the parity-circuit consumer.

## [2026-11-20] — Quantum Error Correction, Rational Pilot Arithmetic, Span Programs, and Semantic Interfaces

### Added

* **Concepts — Quantum error-correction certificates, Kraus recovery, and syndrome circuits**:
  Certify exact `GF(2)` parity-check ranks and CSS logical dimensions `k` via
  kernel-checked Gaussian-elimination witnesses. Provide branch-and-bound
  soundness certificates for CSS distance lower bounds together with
  parity-check-to-Tanner bipartite graph bridges certifying four-cycle exclusion
  and exact girth six. Establish coherent Kraus error recovery over certified
  correctable subspaces—covering mixed states and entanglement with arbitrary
  finite reference systems—and prove channel equivalence between CSS and
  signed-tableau decoders. Formalize ordered-CNOT and bitwise-Hadamard CSS
  syndrome-extraction instruments, gate-indexed bit-flip fault propagation,
  residual weight bounds, and single-shot noisy-syndrome decoding contracts.
* **Concepts — Executed rational pilot moments**: Evaluate the exact empirical
  mean, second moment, and record count of a supplied rational table via binary
  arithmetic that tracks its own Boolean-gate charge. Bound this arithmetic gate
  charge on supplied samples by `3565 * (encodedSize + 1)^4`, and bound the
  output-register width of each rational result by twice the encoded size.
* **Papers — Classical shadows and positive-input span programs**: Verify that
  the binary arithmetic evaluator agrees with the rational pilot moments used in
  classical shadows while charging at least one arithmetic gate per supplied
  record. Construct a literal-supported span-program composition from an outer
  program and explicit inner programs for both Boolean outcomes; for accepting
  inputs with finite input costs, prove two positive witness-size bounds in the
  paired-program model and certify the one-bit identity example.
* **Public interface checks**: Exercise the renamed declarations and new quantum
  error-correction interfaces from ordinary Lean modules—covering Steane and
  non-CSS five-qubit recovery, rank, distance, and girth certificates, and
  syndrome-circuit fault-propagation instances—alongside signed and empty inputs
  for the rational moment evaluator and acceptance and rejection checks for the
  one-bit span-program composition.
* **Bibliography**: Add the cited revision of Shelby Kimmel's *Quantum
  Adversary (Upper) Bound*.

### Changed

* **Semantic declaration names**: Rename 378 declarations across the library to
  reflect their mathematical content, and update imports of the matrix
  optimization evidence module to
  `Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationContractEvidence`.
* **Mathematical documentation**: Rewrite 3,717 generic docstrings to state the
  concrete objects, hypotheses, and guarantees across finite constructions,
  gauge and polynomial interfaces, spinor sampling, matrix words, and rational
  quantum signal processing.

### Fixed

* **Theorem documentation and cross-references**: Supply missing docstrings for
  three public theorems and repair 65 stale declaration references.

---

## [2026-11-18] — Quantum Codes, Circuit Semantics, and Fluid and Optical Models

### Added

* **Foundations — Scaled rational square roots**: Certify natural-scale integer
  square-root floors for nonnegative rational inputs, including zero inputs and
  zero scale, proving fixed-scale monotonicity of the unsigned count and an
  absolute approximation error strictly less than `1` under either sign.
* **Concepts — Error correction and code certificates**: Construct CSS codes
  from classical parity-check matrices and connect syndrome quotient classes,
  logical distance bounds, and certified decoder recovery through shared
  interfaces. Provide signed stabilizer recovery contracts, CSS-to-Pauli
  operator and weight bridges, and permutation-block algebra with reusable rank
  certificates.
* **Concepts — Circuit semantics and resource models**: Establish compositional
  semantics for wire relabelings, local and controlled gates, standard XOR
  oracles, and finite measurement programs, and link compiled
  multi-controlled-NOT networks to their exact matrix denotations and gate
  counts. Track elementary gates, macro gates, oracle queries, and literal
  `T`/`T`-adjoint occurrences in distinct resource units with compositional
  budgeting and query-billing laws.
* **Papers — Quantum error correction**: Link the binary Hamming construction
  in fixed column order to the seven-qubit Steane code and certify its exact
  distance of three, alongside repetition-code and source-coordinate
  constructions. Provide a signed stabilizer presentation of the perfect
  five-qubit code, certifying exact distance three and pure-state recovery for
  every signed single-qubit Pauli error. For the twelve-group routed Armillary
  construction under the channel, shift, and visit-order pairing hypotheses,
  prove static check compatibility, cancellation of the time-ordered check sum,
  at least `6P + 4` encoded qubits for `P` data coordinates per group, and an
  encoding rate strictly above `1/2`.
* **Papers — Query algorithms, oracles, and amplitude amplification**: Connect
  quantum Fourier sampling in Simon's problem to independent uniform draws from
  the hidden subgroup's character annihilator; when the annihilator has known
  size `N >= 2`, bound the expected query count of the rank-stopping procedure
  by `2 log_2 N` and establish exact subgroup recovery on supported sample
  records, alongside conditional single-pass query reductions. Add
  uniform-sampling subgroup-generation bounds, adaptive decision-tree recovery,
  variable-time amplitude amplification cost and coherent-stopping assemblies,
  and a zero-outcome Fourier readout identity. Establish finite joint-coupling
  expected-distance bounds for random permutation oracles, a concrete two-bit
  Deutsch–Jozsa oracle comparison, a two-qubit QFT gate count, and
  additive-oracle resource accounting.
* **Papers — Hamiltonian simulation and linear-system cost models**: Construct
  truncated-Taylor `PREPARE` and `SELECT` circuit words on binary registers with
  identity extension on the encoding complement, factorial-weight preparation
  amplitudes, series remainder bounds, and multi-segment resource and
  conditional operator-error composition bounds. Develop Suzuki multi-product
  operator words, derive approximation-order improvements from moment
  cancellation, and prove quantitative Taylor-defect and state-normalized
  correction bounds under explicit operator-approximation hypotheses, together
  with an unconditional state-normalized algebraic composition identity across
  vanishing intermediate denominators. Add Trotter and Suzuki defect bounds,
  lattice counterexamples identifying hypotheses required in Trotter error
  estimates, and scalar preconditioned and finite-element cost comparisons under
  explicit spectral and scaling assumptions.
* **Papers — Quantum information and sampling interfaces**: Extend
  finite-dimensional state and channel theory with Kraus representations,
  quantum entropy inequalities, fidelity bounds, and conditional capacity,
  protocol, and recovery interfaces, and derive conditional generative-sampling
  implications from explicit sampler and hardness interfaces.
* **Papers — Fluid, optical, and hydrodynamic spin models**: Formalize phase
  winding, circulation quantization, and discrete Kutta–Joukowski lift
  increments in an idealized point-vortex superfluid model under closed
  phase-lift and regularity hypotheses, together with local polar Madelung
  currents, relabeling-charge cancellation, Clebsch curl and helicity-divergence
  identities, and finite vortex-line linking decompositions. Establish complex
  bilinear null-field characterizations, inverse stereographic and Hopf
  unit-sphere identities, quaternion tangent frames on the three-sphere, and
  scalar helicity conservation under integrated balance and duality hypotheses;
  prove Bateman null-field constructions under explicit compatibility conditions
  (paired with non-null counterexamples when compatibility is omitted),
  two-potential reparametrization determinant laws, rational three-sphere
  identities, weighted-homogeneous torus-knot polynomial identities, and
  finite-mode quadratic charge conservation. In idealized finite-dimensional
  hydrodynamic spin models, prove single-spin Rayleigh drift reductions,
  quartic-potential global minimizers, finite ferromagnetic and bipartite
  antiferromagnetic Ising ground-state criteria (contrasting even-cycle
  alternating order with odd-cycle frustration), and network energy dissipation
  under first-order symmetrically coupled gradient dynamics. In an
  auxiliary-coordinate Navier–Stokes linearization model, prove linear readout
  of a cubic term with a time derivative and finite-step termination by strictly
  decreasing total order.
* **Public interface regression suite**: Add 32 strict consumer and
  public-interface test modules, including ordinary `module` consumers and
  executable computability probes, compiled with warnings treated as errors
  ahead of the full kernel axiom audit.
* **Release-history portal and responsive navigation**: Add English and Chinese
  release-history portal pages linked from the home page, header, footer, and
  sidebar navigation, keeping search controls, narrow-screen menus, and keyboard
  focus accessible across desktop and mobile layouts.

### Changed

* **Mathematical naming and source bibliography**: Standardize declaration
  names to reflect their mathematical hypotheses and conclusions, synchronize
  inline source citations across the new developments, and expand the
  bibliography by 10 entries.
* **Documentation site typography**: Adopt modern sans-serif and monospace font
  stacks with language-aware spacing, heading weights, and form-control font
  inheritance across the documentation portal and API pages.
* **Documentation build pipeline**: Support credential-free documentation
  builds with compatible artifact reuse and strict incremental fallback
  compilation when needed, while normalizing canonical source links and
  validating complete HTML output across both read-only and publishing builds.

### Fixed

* **Bibliography citation links**: Align paper-index bibliography links with
  `#ref_` target anchors across the English and Chinese documentation portal
  pages.
* **Continuous integration checks**: Report a completed required build status
  for documentation-only pull requests via input-aware job selection while
  retaining full compilation and kernel axiom auditing for Lean changes, and
  cover documentation-pipeline and typography regressions in lint checks.

## [2026-11-16] — PPT Maps, Quantum State Fidelity, and Gibbs Operators

### Added

* **Library expansion**: Add 1,003 modules and 6,522 explicit public theorem and
  lemma declarations across finite algebra, probability, operator theory, and
  paper-linked mathematical developments.
* **PPT maps and entanglement breaking**: Prove that any ordered composition of at
  least `2(d-1)` PPT maps on complex `d`-by-`d` matrices is entanglement breaking
  for `d >= 2`, together with the corresponding index bound and an interleaving
  bound for a repeated PPT map with completely positive maps. Include Choi-matrix
  characterizations, separable block decompositions, and exact thin singular-value
  expansions.
* **Mixed-state fidelity and measurement**: Extend finite mixed-state interfaces
  with root-fidelity tensor-product and tensor-power identities, Fuchs–van de Graaf
  bounds, CPTP data processing, exact calibration of classical readout, and
  repeated-measurement laws, including zero-copy cases.
* **Gibbs parent operators and spectral gaps**: Develop full Bohr-transition Gibbs
  parent operators, unitary bridges between energy and physical coordinates,
  Gibbs-kernel descriptions, and attained gap eigenoperators. Establish strict
  spectral-gap positivity in dimension at least two (`d >= 2`) at positive inverse
  temperature under the stated scalar-common-commutant condition, with comparison
  estimates retaining their sparse-proposal or finite-certificate hypotheses,
  including the required population-energy bounds.
* **Analytic, algebraic, and discrete foundations**: Add complex-Gaussian moment
  integrals and controlled variance-rescaling bounds; fixed-particle bosonic
  occupation counts and homogeneous-polynomial bridges; explicit left-coset
  intersection and characteristic-`p` group-algebra identities; finite
  Cauchy-kernel positivity; and cost minima over positive integers certified by
  adjacent threshold inequalities.
* **Paper-linked mathematical developments**: Extend paper-linked formalizations
  across Hamiltonian simulation and signal processing; differential equations and
  linear algebra; query complexity and adversaries; graph search and quantum walks;
  finite-group and Fourier methods; number theory and cryptography; quantum
  information and error correction; bosonic and fermionic models; learning,
  statistics, optimization, and semidefinite programming; adiabatic computation and
  metrology; and homology and topological algorithms. Definitions, proved
  fragments, and conditional interfaces retain their stated mathematical scope.
* **Query, statistical, and circuit models**: Formalize finite-field learning
  executions with explicit oracle-query counts, finite Bernoulli
  likelihood-affinity bounds, balanced-qubit phase-preparation comparisons, and
  normalized output states and joint Born laws for modular-exponentiation
  order-finding circuits under the specified finite-carrier and circuit
  assumptions.
* **Worked examples, counterexamples, and stability bounds**: Provide genuine empty
  and nonempty coset-intersection examples alongside direct mixed-state consumers.
  Formalize a minimum-outcome-mass union bound paired with a counterexample to the
  maximum-mass variant, the forward-Euler obstruction to unrestricted A-stability,
  and vector-normalization error bounds retaining their explicit dependence on a
  nonzero target norm.

### Changed

* **Citation metadata and build cache**: Align project citation metadata with
  rolling releases and adopt Lake's default artifact-cache settings.
* **Library navigation and mathematical scope**: Refresh library navigation and
  clarify the provenance and mathematical scope of numerical-range,
  quaternion-field, spinor-preparation, and trine-state developments.

### Fixed

* **Documentation cross-references**: Update documentation cross-references to the
  current quantum-channel, time-evolution, query, and Fourier interfaces.
* **Toolchain compatibility**: Update deprecated Mathlib imports and proof
  interfaces for the pinned toolchain.
* **Rational QSP packet computability**: Provide a computable `Decidable` instance
  for the rational lexicographic endpoint order in the Sturm model and restore
  executable definitions for the rational QSP source-packet generation dispatchers.

---

## [2026-11-15] — Quantum Query, Operator, and Paper Formalizations

### Added

* **Library expansion**: 330 new modules and 3,471 public declarations across
  `Foundations` (11 modules), `Concepts` (245), and `Papers` (74), bringing the
  library to 10,390 modules.
* **Foundations**: Real and rational positive-semidefinite Gram factorizations,
  permanent perturbation and finite-product identities, normalized product
  complex-Gaussian translation bounds, phase-reconstruction stability, and
  projector and amplitude error estimates.
* **Quantum query models and bounds**: Resource-counted circuit and sampling
  interfaces, inverse-free amplitude-estimation bounds, graph-collision and
  cycle reductions, ordered-search SDP-to-circuit bridges, and polynomial-degree
  and spectral-sensitivity query bounds.
* **Polynomial, QSP, and operator constructions**: Laurent-polynomial completion
  and finite quantum signal-processing interfaces, corrected Fourier-grid
  accuracy and operation-count bounds (with formalized counterexamples
  delineating grid and functional-calculus threshold regimes), Cayley-transducer
  evolution approximations, and resource-counted block-encoding and
  Neumann/resolvent constructions.
* **Boolean analysis, quantum information, and CSS algebra**: Product-measure and
  Hamming-slice estimates for Boolean functions, variance/influence comparisons,
  distributional Aaronson–Ambainis equivalences, chain-complex CSS code algebra
  and conditional parameter bounds, finite-dimensional Lindblad mixing/gap
  estimates and two-level Gibbs-oracle lower bounds, linear-optical/Fock
  permanent identities, MQFI completion–separability bridges, and
  unextendibility and quantitative neighborhood stability certificates for the
  canonical dimension-six mutually unbiased basis triple.
* **Paper formalizations**: Exact inverse nonlinear Fourier reconstruction and
  uniqueness for normalized complementary SU(2) polynomial pairs with explicit
  operation-count bounds; linear lower bounds on the exact stabilizer rank of
  the `magicH` and `magicR` state families; finite-field triorthogonal CSS
  algebra together with local-stochastic union/entropy bounds and conditional
  threshold-based distillation overhead and error-decay estimates;
  query-preserving witness-circuit transport, compressed-database models, and
  conditional collision-task query bounds; and conditional cheat-sheet query
  bounds, forrelation range estimates, Krawtchouk polynomial bounds for
  mixedness testing, spatial quantum search guarantees under spectral-gap and
  overlap hypotheses, and commutator-based Trotter error accounting.

### Changed

* **API documentation**: Preserve bibliography outputs across incremental HTML
  regeneration and batch HTML staging cleanup on repeated documentation builds.

---

## [2026-11-14] — Lean 4.35 Module System and Verification Pipeline

### Changed

* **Lean 4.35 `module` system**: Migrated all 10,060 modules across
  `Foundations` (405 modules), `Concepts` (4,437), and `Papers` (5,218) to
  `module`, `public import`, and explicit `public section` export boundaries,
  with normalized module paths, two additional `Foundations/ProbabilityCore`
  modules, and updated root imports in `Qatlib.lean`.

### Added

* **Transitive verification**: Extended sorry-freeness and standard Lean axiom
  checks in `scripts/test.lean` to cover both public and private declarations
  transitively across the imported library.
* **Reproducible API documentation**: Added `docbuild/` configuration, cached
  HTML build scripts, and pipeline regression tests for reproducible API
  documentation generation and GitHub Pages deployment.

---

## [2026-11-13.3] — Third-Party Attribution, Statement Fidelity, and Interactive Explorers

### Added

* **Third-party attribution and governance**: Included Apache-2.0 `NOTICE` and
  upstream copyright and commit provenance headers for adapted `TauCeti` and
  `CausalSmith` (`Causalean`) components in `Foundations/CbmdAnalysis`, together
  with `CODE_OF_CONDUCT.md`, `SECURITY.md`, updated `CITATION.cff` metadata, and
  statement-fidelity reporting templates.
* **Interactive documentation explorers**: Upgraded `scripts/build_site.py` with
  searchable bilingual module, paper, and declaration explorers featuring
  per-layer summaries, inline declaration docstrings, direct source-line links,
  and statement-fidelity highlights.
* **Verification and lint gates**: Folded source-hygiene and `docs/references.bib`
  citation checks into `scripts/lint.lean`, enforced warning-clean (`--wfail`)
  source builds and prebuilt cache-manifest completeness checks, and added
  scheduled fresh kernel-replay verification.

### Changed

* **Mathematical statement fidelity**: Clarified hypotheses and result
  statements across paper formalizations including triangle finding
  (`TriangleFind14`), quantum linear systems (`QLSBeyondCond25`), dimension-six
  mutually unbiased bases (`MUBSixOpenAI26`), spectral gaps (`SpectralGap11`),
  and element distinctness (`ElemDistinct00`).
* **Namespace and instance scoping**: Scoped root-level declarations and Mathlib
  typeclass instances into `Qatlib` namespaces across 6,544 modules and restored
  qualified identifiers in complex-analysis developments.

---

## [2026-11-13.2] — Documentation Guide Heading Parsing

### Fixed

* **Guide rendering**: Ignore `#` comment lines inside fenced shell code blocks
  when extracting top-level Markdown headings in `scripts/build_site.py`,
  preserving the `Qatlib` page title across both English and Chinese `README`
  guides.

---

## [2026-11-13] — Paper Formalizations, Bilingual Portal, and Cross-Platform Cache

### Added

* **Paper formalizations**: Added 278 modules across 114 `Papers` directories
  (bringing `Qatlib` to 10,058 modules across `Foundations`, `Concepts`, and
  `Papers`), covering multivariate mean estimation, sublinear partition testing,
  circuit-depth bounds, quantum SDP solvers, Gevrey gradient methods, graph
  property testing, quantum dynamic programming, zero-sum game algorithms,
  block-encoded matrix powers, free-fermion dynamics, quantum regression, and
  universal quantum walks, with expanded `docs/references.bib` citations.
* **Bilingual documentation portal**: Added `scripts/build_site.py` and project
  wordmark assets to publish a unified English and Chinese documentation site
  alongside `doc-gen4` API reference pages.
* **Targeted kernel auditing**: Updated `scripts/test.lean` to support both
  full-library and targeted per-module kernel axiom audits via `lake --no-build lean`.

### Changed

* **Cross-platform Lake artifact cache**: Enabled native Lake v4.35
  platform-independent artifact caching (`enableArtifactCache = true`,
  `platformIndependent = true`) with repository-scoped manifest resolution in
  `scripts/get_cache.lean`.

---

## [2026-11-11.2] — Module Curation, Bibliography Standardization, and Docs Cache Verification

### Changed

* **Module curation and docstrings**: Refined the promoted `Papers` module
  selection (consolidating `Qatlib` at 9,780 verified modules across 403
  `Foundations`, 4,437 `Concepts`, and 4,940 `Papers` modules) and standardized
  module docstrings across 44 files.
* **Bibliography and documentation verification**: Completed missing literature
  entries in `docs/references.bib`, aligned `Qatlib.lean` root-import ordering
  checks in `scripts/lint.lean` with module-name sorting, and verified prebuilt
  Lake cache manifests before running `doc-gen4` in documentation builds.

---

## [2026-11-11] — Quantum Gauge, Matrix-Access, and Paper Formalizations

### Added

* **Library expansion**: Added 2,663 verified modules across `Foundations` (23
  modules), `Concepts` (718), and `Papers` (1,922 across 454 paper directories),
  expanding `Qatlib` from 7,267 to 9,930 modules.
* **Foundations and Concepts**: Added decision-risk bounds, finite-precision
  arithmetic, finite-sample statistics, matrix algebra, operator calculus, and
  probability concentration in `Foundations`; and effective gauge reductions,
  matrix-access and block-encoding backends, spinor sampling, copy-decision
  bounds, contour-integral operator representations, query complexity, Fourier
  recovery, mixed-state fidelity, Monte Carlo mean estimation, finite LOCC, and
  classical shadow models in `Concepts`.
* **Paper formalizations**: Expanded literature formalizations across ground-
  and superconducting-state preparation, Crouzeix linear-system bounds, causal
  hierarchies, certified randomness, shallow-circuit advantages and Lindbladian
  simulation, QAOA and spin-boson optimization, quantum LWE, truncated Taylor
  simulation, unambiguous measurement, and quantum interactive proofs.
* **Bibliography and build pipeline**: Added `docs/references.bib` (447 BibTeX
  entries) for API reference citation linking and introduced the `Build`
  verification workflow with precompiled Lake cache resolution and kernel axiom
  auditing.

---

## [`v4.35.0`] — Initial Lean v4.35.0 Baseline (2026-11-10)

* Initial open-source baseline of `Qatlib` on `leanprover/lean4:v4.35.0`,
  `mathlib4` (`v4.35.0`), and `Physlib` (`v4.35.0`), comprising 7,267 modules
  organized into `Foundations` (380 modules), `Concepts` (3,719), and `Papers`
  (3,168) with `lake exe get_cache`, `lake lint`, and `lake test` kernel axiom
  auditing.
