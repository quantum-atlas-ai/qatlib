/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.HspRecovery.Reduction.PhaseReadoutSynthesisDefs
public import QatlibTests.ContractDefectEvidenceHasFixedGateBackendRegression

@[expose] public section

open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.FourierReductionCoreRegression
open QatlibTests.ContractDefectEvidenceHasFixedGateBackendRegression.QatlasEvidence
open QatlibTests.ContractDefectEvidenceHasFixedGateBackendRegression
open Qatlib.Concepts.QspSimulation.Achievability.HasRealParity
open Qatlib.Concepts.QspSimulation.Achievability.IsPhase
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
/-!
# Full-contract counterexample for the endpoint contract `FullLocalClassifierContract`

A zero-wire local dyadic program must be empty. The constant-false signed
classifier is the unitary scalar -1, so its basis-state squared error is 4.
This refutes the third conjunct of the original endpoint contract at ε = 1.
The complete proposition is restated only to bind that counterexample to
`FullLocalClassifierContract`; no positive synthesis is claimed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.SpectralEstimationAndWalkRegression

open Qatlib.Foundations.PureStateMath
open Matrix
open scoped Classical BigOperators

/-- There are no local gates on the empty register. -/
theorem zero_wire_local_word (gs : List (LocalQFTGate 0)) : gs = [] := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    cases g with
    | h i => exact Fin.elim0 i
    | cp i _ _ _ => exact Fin.elim0 i
    | swap i _ => exact Fin.elim0 i

/-- The false classifier is exactly the existing scalar negative-phase witness. -/
theorem zero_wire_false_classifier :
    Qatlib.Concepts.HspRecovery.ReductionCore.encodedSignClassifier 0 (fun _ => false) = QatlasEvidence.uNeg := by
  ext i j
  rw [Subsingleton.elim i j]
  simp [Qatlib.Concepts.HspRecovery.ReductionCore.encodedSignClassifier, QatlasEvidence.uNeg]

/-- Every local word has the same nonzero error against this legitimate target. -/
theorem zero_wire_classifier_error (gs : List (LocalQFTGate 0)) :
    Qatlib.Concepts.HspRecovery.ReductionCore.localProgramError gs (Qatlib.Concepts.HspRecovery.ReductionCore.encodedSignClassifier 0 (fun _ => false))
      QatlasEvidence.r0 = 4 := by
  rw [zero_wire_local_word gs, zero_wire_false_classifier]
  simpa only [Qatlib.Concepts.HspRecovery.ReductionCore.localProgramError, localProgramMatrix_nil, Matrix.one_mulVec] using
    QatlasEvidence.error_zero

/-- The quantified synthesis capability fails already on a signed classifier. -/
theorem not_local_classifier_synthesis : ¬ Qatlib.Concepts.HspRecovery.ReductionCore.HasLocalPhaseWordClassifierSynthesis := by
  rintro ⟨_, _, hc⟩
  obtain ⟨gs, herr, _⟩ := hc 0 (fun _ => false) 1 (by norm_num)
  have h := herr QatlasEvidence.r0
  rw [zero_wire_classifier_error] at h
  norm_num at h

/-- Exact restatement of the original endpoint contract. -/
def FullLocalClassifierContract : Prop :=
  -- 1. Source boundary (proven, restated): the local dyadic program ledger —
  -- `QAtlaslib.localDyadicProgram_run_adjoint_cost`: the adjoint program
  -- is the conjugate transpose and is involutive, both programs are unitary
  -- circuits with zero queries, and both pay exactly the program length in
  -- macro gates (the dyadic QFT program account that the backend extends).
  (∀ (n : ℕ) (gs : List (LocalQFTGate n)),
    localProgramMatrix (localProgramAdjoint gs) = (localProgramMatrix gs)ᴴ ∧
      localProgramAdjoint (localProgramAdjoint gs) = gs ∧
      Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit (localProgramCircuit gs) ∧
      Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (localProgramCircuit gs) = 0 ∧
      Qatlib.Foundations.QueryWordCore.Circuit.GateCount (localProgramCircuit gs) = gs.length ∧
      Qatlib.Foundations.QueryWordCore.Circuit.GateCount (localProgramCircuit (localProgramAdjoint gs)) = gs.length) ∧
  -- 2. Source boundary (proven, restated): the finite rational exhaustive
  -- synthesis ledger —
  -- `QAtlaslib.SignalProcessing.FinitePhase.finite_rational_phase_synthesis_terminates`:
  -- rational coefficient tables of degree `≤ d` with `d`-parity and `|·| ≤ 1`
  -- on `[-1,1]` terminate with unit-modulus Gaussian-rational phase data of
  -- score at most `2^(-k)` inside the countable enumeration ledger
  -- `tested ≤ 1 + N^(d+1)`, `responseRounds = tested·d`,
  -- `coefficientVisits = tested·(d+1)`, backend/table `(0,0)` or `(1,N-1)`.
  -- This is the countable account; it is not an arbitrary real input and not a
  -- fixed finite-gate synthesis (conjuncts 10–12).
  (∀ (p : List ℚ) (d : ℕ) (eps : ℚ),
    0 < eps → (realTarget p).degree ≤ (d : WithBot ℕ) →
      Qatlib.Concepts.QspSimulation.Achievability.HasRealParity d (realTarget p) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(realTarget p).eval x| ≤ 1) →
      let result := finitePhaseSynthesis p d eps
      let k := phaseToleranceBits eps
      let N := 2 ^ phaseGridBits d k
      ∃ data : PhaseData, result.value = some data ∧ data.phases.length = d ∧
        ‖Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.gaussianRatComplex data.base‖ = 1 ∧
        (∀ z ∈ data.phases, ‖Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.gaussianRatComplex z‖ = 1) ∧
        (scoreData p d data).1.1 ≤ (1 / 2 : ℚ) ^ k ∧
        1 ≤ result.tested ∧ result.tested ≤ 1 + N ^ (d + 1) ∧
        result.responseRounds = result.tested * d ∧
        result.coefficientVisits = result.tested * (d + 1) ∧
        (result.backendCalls = 0 ∧ result.tableMultiplications = 0 ∨
          result.backendCalls = 1 ∧ result.tableMultiplications = N - 1)) ∧
  -- 3. Local-gate phase-word/classifier synthesis: every encoded phase word
  -- with an arbitrary real angle map and every encoded signed classifier admit
  -- local dyadic gate programs realizing them basiswise within `eps`, with
  -- explicit width-budget-times-precision gate ledgers.
  (Qatlib.Concepts.HspRecovery.ReductionCore.HasLocalPhaseWordClassifierSynthesis) ∧
  -- 4. Efficient phase inversion: one polynomial-time Post–Turing machine on
  -- the binary target tape returns, for every rational target meeting the
  -- original finite-synthesis hypotheses, phase data meeting the original
  -- success events (full phase count, unit moduli, score `≤ 2^(-k)`, real-axis
  -- response `≤ eps` on `[-1,1]`).
  (Qatlib.Concepts.HspRecovery.ReductionCore.HasEfficientPhaseInversion) ∧
  -- 5. Stable inversion: the native score is Lipschitz in the target
  -- coefficients with constant `(d+1)`, so inversion answers are stable under
  -- coefficientwise perturbations.
  (Qatlib.Concepts.HspRecovery.ReductionCore.phaseScoreStability) ∧
  -- 6. General real effective quantization: every real admits a dyadic integer
  -- code within any positive tolerance at denominator width logarithmic in the
  -- tolerance, with an explicit integer numerator ledger.
  (Qatlib.Concepts.HspRecovery.ReductionCore.HasGeneralRealQuantization) ∧
  -- 7. Integer bit backend: every real angle map compiles to dyadic integer
  -- phase data and a local gate program of the quantized word, with the
  -- explicit integer bit-time ledger `localProgramBitCost` and workspace
  -- `localProgramSpaceBits`.
  (Qatlib.Concepts.HspRecovery.ReductionCore.HasIntegerBitBackend) ∧
  -- 8. Paid `U^(2^j)` expansion: the power-of-two oracle is `2^j` sequential
  -- forward queries of the original `U`, evaluating to the iterated product
  -- `U^(2^j)` and paying exactly `2^j` queries and zero macro gates — never one
  -- free power oracle.
  (∀ (H : Type) [Fintype H] [DecidableEq H] (U : Matrix H H ℂ) (j : ℕ),
    evaluate U (Qatlib.Concepts.HspRecovery.ReductionCore.powerTwoOracleWord j) = Qatlib.Concepts.HspRecovery.ReductionCore.oraclePowerIterate U (2 ^ j) ∧
      adjointQueryCount (Qatlib.Concepts.HspRecovery.ReductionCore.powerTwoOracleWord (H := H) j) = 2 ^ j ∧
      adjointGateCount (Qatlib.Concepts.HspRecovery.ReductionCore.powerTwoOracleWord (H := H) j) = 0) ∧
  -- 9. No free controlled/adjoint capability: zero-query words are
  -- oracle-independent, no zero-query word equals `U†` for all unitaries `U`,
  -- and no fixed matrix equals the controlled oracle of all unitaries `U` —
  -- an unknown uncontrolled oracle yields neither capability for free.
  (Qatlib.Concepts.HspRecovery.ReductionCore.zeroQueryWordOracleIndependent ∧ Qatlib.Concepts.HspRecovery.ReductionCore.zeroQueryAdjointImpossible ∧
    Qatlib.Concepts.HspRecovery.ReductionCore.zeroQueryControlledImpossible) ∧
  -- 10. Cantor boundary: no countable enumeration covers the reals, so a
  -- countable exhaustive synthesis cannot hit every real target.
  (Qatlib.Concepts.HspRecovery.ReductionCore.noCountableRealCoverage) ∧
  -- 11. Machin/Cayley rational boundary: the rational Gaussian backend does
  -- not provide arbitrary real effective input — some real phase is not the
  -- argument of any rational Gaussian point on the unit circle.
  (Qatlib.Concepts.HspRecovery.ReductionCore.rationalBackendMissesRealPhase) ∧
  -- 12. Fixed finite-gate boundary: a fixed finite local program realizes one
  -- matrix, so no fixed finite gate list synthesizes all phase words.
  (Qatlib.Concepts.HspRecovery.ReductionCore.noFixedFiniteGatePhaseSynthesis)


/-- The full endpoint demands the impossible classifier capability. -/
theorem not_full_local_classifier_contract : ¬ FullLocalClassifierContract := by
  intro h
  exact not_local_classifier_synthesis h.2.2.1

/-- The witness is a unitary signed classifier, including the width-zero boundary. -/
example : Qatlib.Concepts.HspRecovery.ReductionCore.encodedSignClassifier 0 (fun _ => false) ∈ Matrix.unitaryGroup (Reg 0) ℂ := by
  rw [zero_wire_false_classifier]
  exact QatlasEvidence.uNeg_unitary

/-- The allowed word and actual error are consumed together. -/
example (gs : List (LocalQFTGate 0)) : gs = [] ∧
    Qatlib.Concepts.HspRecovery.ReductionCore.localProgramError gs (Qatlib.Concepts.HspRecovery.ReductionCore.encodedSignClassifier 0 (fun _ => false))
      QatlasEvidence.r0 = 4 :=
  ⟨zero_wire_local_word gs, zero_wire_classifier_error gs⟩

end Qatlib.Tests.SpectralEstimationAndWalkRegression

end QatlibTests.FourierReductionCoreRegression
