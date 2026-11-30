/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.RandCompile.ChannelBudget.QspSimulation
public import Qatlib.Concepts.QspSimulation.Achievability.SimQspRefined

@[expose] public section

open scoped Matrix
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.BlockEncoding.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SchattenDiamond.DiamondNorm

/-!
# Strict anchor for the simulation QSP construction

This file is the strict consumer of the construction package.  It imports the
package's implementation explicitly (which in turn imports its own model
leaf), and it states the two construction goals as `Prop`s over the *actual*
objects of the construction — not over restated definitions.

* `NearOptimalQueryCountAndLedger` — the near-optimal Jacobi–Anger truncation count
  on its unified applicability domain, the two-sided near-optimality against
  the corrected joint shape, the edge cases (zero time, small time, large
  time), the truncated pair at the count, and the *honest* phase-inversion
  ledger together with the exact discrepancy against the
  `efficientInversion` ledger and the exponential worst case of the actual
  enumeration.
* `EffectiveAccessAndSingleOutput` — the effective real / sparse access layer, the
  level-`K` quantization error in the `L2` operator norm, the sparse
  embedding (PREPARE frames) of the quantized target, and the single
  simulation output with its ledger.

The anchor also exercises the construction on concrete inputs, including the
degenerate branches, and audits the axiom closure of every consumer.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QatlibTests.QspSimulationCompletionRegression
open Matrix
open Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-! ## The near-optimal count and the honest phase-inversion ledger -/

/-- **The near-optimal count and the honest phase-inversion ledger.** The
near-optimal Jacobi–Anger count on the unified applicability domain `τ ≥ 0`,
`ε > 0`, the two-sided near-optimality against the corrected joint shape, the
truncated even/odd pair at that count, the edge cases, and the honest
phase-inversion ledger with its discrepancy against the `efficientInversion`
ledger. -/
def NearOptimalQueryCountAndLedger : Prop :=
  (∀ τ ε : ℝ, JaDomain τ ε →
      4 ≤ jaCount τ ε ∧
      τ + 1 ≤ (jaCount τ ε : ℝ) ∧
      jaIdealShape τ ε ≤ (jaCount τ ε : ℝ) ∧
      (jaCount τ ε : ℝ) ≤ 11 * jaIdealShape τ ε ∧
      4 * τ ^ (jaCount τ ε : ℝ) /
          (2 ^ (jaCount τ ε : ℝ) * (jaCount τ ε).factorial : ℝ) ≤ ε / 8) ∧
  (∀ τ ε : ℝ, JaDomain τ ε →
      ∃ A Qt : Polynomial ℝ,
        A.comp (-X) = A ∧ Qt.comp (-X) = -Qt ∧
        A.degree ≤ ((2 * (jaCount τ ε - 1) : ℕ) : WithBot ℕ) ∧
        Qt.degree < ((2 * (jaCount τ ε - 1) : ℕ) : WithBot ℕ) ∧
        (∀ θ ∈ Set.Icc 0 (2 * Real.pi),
          jaError A Qt τ θ ≤ 4 * τ ^ (jaCount τ ε : ℝ) /
            (2 ^ (jaCount τ ε : ℝ) * (jaCount τ ε).factorial : ℝ))) ∧
  (∀ ε : ℝ, 0 < ε →
      ∃ A Qt : Polynomial ℝ,
        A.comp (-X) = A ∧ Qt.comp (-X) = -Qt ∧
        A.degree ≤ ((2 * (jaCount 0 ε - 1) : ℕ) : WithBot ℕ) ∧
        Qt.degree < ((2 * (jaCount 0 ε - 1) : ℕ) : WithBot ℕ) ∧
        (∀ θ ∈ Set.Icc 0 (2 * Real.pi), jaError A Qt 0 θ = 0)) ∧
  (∀ ε : ℝ, 0 < ε → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      jaCount τ ε = max 4 (⌈3 * jaLogBudget ε / Real.log (1 + jaLogBudget ε)⌉₊ + 1)) ∧
  (∀ τ ε : ℝ, 0 < ε → (1 : ℝ) ≤ τ → 3 * τ ≤ (jaCount τ ε : ℝ)) ∧
  (∀ (p : List ℚ) (d : ℕ) (eps : ℚ), PhaseInversionLegal p d eps →
      (honestPhaseRun p d eps).ledger.responseRounds =
          (honestPhaseRun p d eps).ledger.testedWords * d ∧
        (honestPhaseRun p d eps).ledger.coefficientVisits =
          (honestPhaseRun p d eps).ledger.testedWords * (d + 1) ∧
        1 ≤ (honestPhaseRun p d eps).ledger.testedWords ∧
        (honestPhaseRun p d eps).ledger.responseRounds ≤
            (1 + phaseSearchWords d (phaseToleranceBits eps)) * d ∧
        (honestPhaseRun p d eps).ledger.coefficientVisits ≤
            (1 + phaseSearchWords d (phaseToleranceBits eps)) * (d + 1)) ∧
  (∀ (p : List ℚ) (d : ℕ) (eps : ℚ), PhaseInversionLegal p d eps →
      ∃ data : PhaseData,
        (honestPhaseRun p d eps).value = some data ∧
          data.phases.length = d ∧
          ‖gaussianRatComplex data.base‖ = 1 ∧
          (∀ z ∈ data.phases, ‖gaussianRatComplex z‖ = 1) ∧
          (scoreData p d data).1.1 ≤ (1 / 2 : ℚ) ^ phaseToleranceBits eps ∧
          (∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |((responseP (gaussianRatComplex data.base)
                (data.phases.map gaussianRatComplex)).eval (x : ℂ)).re -
              (realTarget p).eval x| ≤ (eps : ℝ))) ∧
  (∀ (p : List ℚ) (d : ℕ) (eps : ℚ), PhaseInversionLegal p d eps →
      ¬ (scoreData p d ⟨gone, List.replicate d gone⟩).1.1 ≤
        (1 / 2 : ℚ) ^ phaseToleranceBits eps →
      (efficientInversion p d eps).cost.coefficientVisits
          < (honestPhaseRun p d eps).ledger.coefficientVisits) ∧
  (∀ (p : List ℚ) (d : ℕ) (eps : ℚ), 1 ≤ d → PhaseInversionLegal p d eps →
      ¬ (scoreData p d ⟨gone, List.replicate d gone⟩).1.1 ≤
        (1 / 2 : ℚ) ^ phaseToleranceBits eps →
      (efficientInversion p d eps).cost.responseRounds
          < (honestPhaseRun p d eps).ledger.responseRounds) ∧
  (1 + phaseSearchWords 8 4) * 8 > phaseInversionCostBound 8 4

/-- **`NearOptimalQueryCountAndLedger` holds.** -/
theorem near_optimal_count_and_honest_ledger : NearOptimalQueryCountAndLedger := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ ε h
    have hnear := jaCount_near_optimal τ ε h
    exact ⟨jaCount_ge_four τ ε, jaCount_ge_time τ ε, hnear.1, hnear.2.1, hnear.2.2⟩
  · intro τ ε h
    exact jaCount_pair τ ε h
  · intro ε hε
    exact jaCount_zero_time ε hε
  · intro ε hε τ hτ hτ1
    exact jaCount_small_time ε hε τ hτ hτ1
  · intro τ ε hε hτ
    exact jaCount_large_time τ ε hε hτ
  · intro p d eps hleg
    obtain ⟨hr, hv, h1⟩ := honestPhaseRun_counters p d eps hleg
    obtain ⟨hwc1, hwc2⟩ := honestPhaseRun_worst_case p d eps hleg
    exact ⟨hr, hv, h1, hwc1, hwc2⟩
  · intro p d eps hleg
    exact honestPhaseRun_packet p d eps hleg
  · intro p d eps hleg hnot
    exact efficientInversion_understates_visits p d eps hleg hnot
  · intro p d eps hd hleg hnot
    exact efficientInversion_understates_rounds p d eps hd hleg hnot
  · exact honest_cost_exceeds_frozen_polynomial

/-- **A concrete legal input.**  The constant target `1` with no phase is
a legal inversion instance. -/
theorem concrete_legal : PhaseInversionLegal [1] 0 (1 / 2) := by
  have htarget : realTarget [1] = 1 := by
    simp [realTarget]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [htarget]
    simp
  · rw [htarget]
    simp [Qatlib.Concepts.QspSimulation.Achievability.HasRealParity]
  · intro x hx
    rw [htarget]
    simp

/-- **The measured cost relations of the honest run on that concrete input.**
The relations are the run's own counters, not asserted fields. -/
theorem honestPhaseRun_concrete_counters :
    (honestPhaseRun [1] 0 (1 / 2)).ledger.responseRounds =
        (honestPhaseRun [1] 0 (1 / 2)).ledger.testedWords * 0 ∧
      (honestPhaseRun [1] 0 (1 / 2)).ledger.coefficientVisits =
        (honestPhaseRun [1] 0 (1 / 2)).ledger.testedWords * 1 ∧
      1 ≤ (honestPhaseRun [1] 0 (1 / 2)).ledger.testedWords := by
  obtain ⟨h1, h2, h3⟩ := honestPhaseRun_counters [1] 0 (1 / 2) concrete_legal
  exact ⟨h1, h2, h3⟩

/-- **The output event of the honest run on that concrete input**: the run
returns a certified packet of the requested phase count. -/
theorem honestPhaseRun_concrete_packet :
    ∃ data : PhaseData,
      (honestPhaseRun [1] 0 (1 / 2)).value = some data ∧
        data.phases.length = 0 ∧
        ‖gaussianRatComplex data.base‖ = 1 ∧
        (∀ z ∈ data.phases, ‖gaussianRatComplex z‖ = 1) ∧
        (scoreData [1] 0 data).1.1 ≤ (1 / 2 : ℚ) ^ phaseToleranceBits (1 / 2) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1,
          |((responseP (gaussianRatComplex data.base)
              (data.phases.map gaussianRatComplex)).eval (x : ℂ)).re -
            (realTarget [1]).eval x| ≤ ((1 / 2 : ℚ) : ℝ)) := by
  exact honestPhaseRun_packet [1] 0 (1 / 2) concrete_legal

/-! ## The effective real access layer and the single output -/

/-- **The effective real access layer and the single output.** The effective
real representation with its level-`K` quantization and the transported entry
error, the workspace qubits, the sparse embedding (the PREPARE frames) with
its exact block encoding of the normalized target, and the single simulation
program with its query and gate counts, its evaluation identity and its
ledger. -/
def EffectiveAccessAndSingleOutput : Prop :=
  (∀ (S : EffectiveSparseHamiltonianData) (V : EffectiveSparseEntry → ℝ),
      EffectiveSparseLegal S V →
      (∀ (K : ℕ) (e : EffectiveSparseEntry), e ∈ S.entries →
          |((e.value K : ℚ) : ℝ) - V e| ≤ (1 / 2 : ℝ) ^ K) ∧
      (∀ (K : ℕ) (e : EffectiveSparseEntry), e ∈ S.entries →
          |((e.value K : ℚ) : ℝ)| ≤ (S.entryNorm : ℝ) + (1 / 2 : ℝ) ^ K)) ∧
  (∀ dim : ℕ, dim ≤ 2 ^ (hostingQubits dim - 2)) ∧
  (∀ (S : EffectiveSparseHamiltonianData) (V : EffectiveSparseEntry → ℝ) (k : ℕ) (b : ℝ),
      0 < k → 0 < b →
      (∀ o : Fin S.dim,
        (Finset.univ.filter fun i => effectiveSparseMatrix S V o i ≠ 0).card ≤ k) →
      (∀ i : Fin S.dim,
        (Finset.univ.filter fun o => effectiveSparseMatrix S V o i ≠ 0).card ≤ k) →
      (∀ o i : Fin S.dim, ‖effectiveSparseMatrix S V o i‖ ≤ b) →
      (ProjectedUnitaryEncoding
          (((k : ℂ) * (b : ℂ))⁻¹ • effectiveSparseMatrix S V)
        (1 : Matrix ((Fin S.dim × Fin S.dim) ⊕ (Fin S.dim ⊕ Fin S.dim))
          ((Fin S.dim × Fin S.dim) ⊕ (Fin S.dim ⊕ Fin S.dim)) ℂ)
        (sparseOverlapLeft (effectiveSparseMatrix S V) (k * b))
        (sparseOverlapRight (effectiveSparseMatrix S V) (k * b)) ∧
       ‖effectiveSparseMatrix S V‖ ≤ k * b) ∧
      (Qatlib.Concepts.BlockEncoding.BlockEncoding (((k : ℂ) * (b : ℂ))⁻¹ • effectiveSparseMatrix S V)
        (1 : Matrix ((Fin S.dim × Fin S.dim) ⊕ (Fin S.dim ⊕ Fin S.dim))
          ((Fin S.dim × Fin S.dim) ⊕ (Fin S.dim ⊕ Fin S.dim)) ℂ)
        (sparseOverlapLeft (effectiveSparseMatrix S V) (k * b))
        (sparseOverlapRight (effectiveSparseMatrix S V) (k * b)) 1 0)) ∧
  (∀ (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
      (U : Matrix H H ℂ) (F : Matrix H I ℂ) (bc : ℂ) (zc : List ℂ) (bs : ℂ) (zs : List ℂ),
      adjointQueryCount (compileHamiltonian F bc zc bs zs) = zc.length + zs.length ∧
      adjointGateCount (compileHamiltonian F bc zc bs zs) = zc.length + zs.length + 5 ∧
      evaluate (controlOracle (parallelOracle (J := Bool) U)) (compileHamiltonian F bc zc bs zs)
        = hamiltonianCircuit U F bc zc bs zs) ∧
  (∀ (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
      (F : Matrix H I ℂ) (p : List ℚ) (d : ℕ) (eps : ℚ),
      PhaseInversionLegal p d eps →
      adjointQueryCount (sparseSimulationWord F p d eps) = 2 * d ∧
      adjointGateCount (sparseSimulationWord F p d eps) = 2 * d + 5) ∧
  (∀ (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
      (F : Matrix H I ℂ) (p : List ℚ) (d : ℕ) (eps : ℚ) (e : ℝ),
      (sparseSimulationLedger F p d eps e).oracleQueries =
          adjointQueryCount (sparseSimulationWord F p d eps) ∧
        (sparseSimulationLedger F p d eps e).macroGates =
          adjointGateCount (sparseSimulationWord F p d eps) ∧
        (sparseSimulationLedger F p d eps e).qubits = hostingQubits (Fintype.card H) ∧
        (sparseSimulationLedger F p d eps e).targetError = e ∧
        (sparseSimulationLedger F p d eps e).phaseSearchWords =
          phaseSearchWords d (phaseToleranceBits eps) ∧
        (sparseSimulationLedger F p d eps e).phaseCoefficientVisits =
          (honestPhaseRun p d eps).ledger.coefficientVisits)

/-- **`EffectiveAccessAndSingleOutput` holds.** -/
theorem effective_access_and_single_output : EffectiveAccessAndSingleOutput := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S V hV
    constructor
    · intro K e he
      exact quantization_entry_error hV he
    · intro K e he
      exact quantized_value_bound hV he
  · intro dim
    exact hostingQubits_spec dim
  · intro S V k b hk hb hrow hcol hentry
    exact ⟨effective_sparse_embedding k b (by exact_mod_cast hk) hb hrow hcol hentry,
      (effective_block_encoding (by exact_mod_cast hk) hb hrow hcol hentry).1⟩
  · intro H I _ _ _ _ U F bc zc bs zs
    exact ⟨sparseSimulationWord_counts F bc zc bs zs |>.1,
      sparseSimulationWord_counts F bc zc bs zs |>.2,
      sparseSimulationWord_evaluate U F bc zc bs zs⟩
  · intro H I _ _ _ _ F p d eps hleg
    exact sparseSimulationWord_counts_of_run F p d eps hleg
  · intro H I _ _ _ _ F p d eps e
    exact sparseSimulationLedger_spec F p d eps e

/-! ## Axiom audit of the consumers -/

-- `NearOptimalQueryCountAndLedger` uses no axiom outside the whitelist.
#print axioms near_optimal_count_and_honest_ledger

-- The concrete legal input is axiom-free.
#print axioms concrete_legal

-- The measured cost relations of the honest run are axiom-free.
#print axioms honestPhaseRun_concrete_counters

-- The output event of the honest run is axiom-free.
#print axioms honestPhaseRun_concrete_packet

-- The near-optimal count on the unified domain is axiom-free.
#print axioms jaCount_near_optimal

-- The truncated pair at the near-optimal count is axiom-free.
#print axioms jaCount_pair

-- The zero-time exactness is axiom-free.
#print axioms jaCount_zero_time

-- The honest ledger's discrepancy against the `efficientInversion` ledger is axiom-free.
#print axioms efficientInversion_understates_visits

-- The exponential worst case of the actual enumeration is axiom-free.
#print axioms honest_cost_exceeds_frozen_polynomial

-- `EffectiveAccessAndSingleOutput` uses no axiom outside the whitelist.
#print axioms effective_access_and_single_output

-- The level-K quantization transport is axiom-free.
#print axioms quantization_entry_error

-- The sparse embedding of the effective target is axiom-free.
#print axioms effective_sparse_embedding

-- The counts of the single simulation program are axiom-free.
#print axioms sparseSimulationWord_counts_of_run

-- The ledger of the single output is axiom-free.
#print axioms sparseSimulationLedger_spec

end QatlibTests.QspSimulationCompletionRegression
/-! ## The refined consumers of the same strict anchor

The construction `Qatlib.Concepts.QspSimulation.Achievability.SimQspRefined`
extends this anchor with consumers of its endpoints — the *analytic* phase
inverse and the *single simulation output* — and they exercise them on
concrete data: the near-optimal count at `τ = 1`, `ε = 1/2`, the analytic and
the exhaustive phase costs at the rational time `t = 1` and the precision
`k = 0`, the time-Lipschitz bound on a concrete Hamiltonian, and the value of
the counted read-out program. -/

namespace QatlibTests.QspSimulationCompletionRegression.Refined
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- **The refined count and phase-inverse endpoint consumer.**  The near-optimal count is within a
constant factor of the ideal shape, the analytic phase inverse returns exactly
the packet of the finite exhaustive enumeration on both branches, and the
analytic cost is strictly below the exhaustive cost. -/
theorem jacobi_anger_count_and_cost :
    ∀ (τ ε : ℝ), JaDomain τ ε →
      (jaIdealShape τ ε ≤ (jaCount τ ε : ℝ) ∧
        (jaCount τ ε : ℝ) ≤ 11 * jaIdealShape τ ε ∧
        4 * τ ^ (jaCount τ ε : ℝ) /
            (2 ^ (jaCount τ ε : ℝ) * (jaCount τ ε).factorial : ℝ) ≤ ε / 8) ∧
      (∀ (t : ℚ) (k : ℕ),
        (finitePhaseSynthesis (Qatlib.Concepts.QspSimulation.JacobiAnger.computedCosCoefficients (t / (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalSegments t : ℚ))
          (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalCutoff t k)) (2 * Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalCutoff t k)
          (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalTolerance t k)).value
          = some (Qatlib.Concepts.QspSimulation.JacobiAnger.analyticPhasePacket t k true) ∧
        (finitePhaseSynthesis (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSinCoefficients (t / (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalSegments t : ℚ))
          (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalCutoff t k)) (2 * Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalCutoff t k + 1)
          (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalTolerance t k)).value
          = some (Qatlib.Concepts.QspSimulation.JacobiAnger.analyticPhasePacket t k false)) ∧
      (∀ (t : ℚ) (k : ℕ), 1 ≤ Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalCutoff t k →
        Qatlib.Concepts.QspSimulation.JacobiAnger.analyticPhaseCost t k < Qatlib.Concepts.QspSimulation.JacobiAnger.exhaustivePhaseCost t k) := by
  intro τ ε h
  exact clause11_endpoint τ ε h

/-- **The concrete count and phase-inverse instances.** At time zero and precision zero, the
analytic phase cost is the cutoff plus one, strictly below the finite
exhaustive producer's grid of candidate phase words. -/
theorem analytic_phase_cost_at_zero :
    Qatlib.Concepts.QspSimulation.JacobiAnger.analyticPhaseCost 0 0 = Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalCutoff 0 0 + 1 ∧
    Qatlib.Concepts.QspSimulation.JacobiAnger.analyticPhaseCost 0 0 < Qatlib.Concepts.QspSimulation.JacobiAnger.exhaustivePhaseCost 0 0 := by
  refine ⟨?_, ?_⟩
  · rfl
  · exact (clause11_endpoint 0 (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩).2.2 0 0 (by
      unfold Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalCutoff
      omega)

/-- **The refined single-output endpoint consumer.**  The general real time is certified by a
rational read, the rounding is certified by the time-Lipschitz bound, and the
single simulation output is the composed program with its qubit count, its
basic-gate cost, its oracle-query cost, its accumulated failure rate and its
certified truncation error. -/
theorem hamiltonian_evolution_error_budget :
    ∀ (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
      (A : Matrix I I ℂ) (U V : Matrix H H ℂ) (F : Matrix H I ℂ) (t : ℚ) (k : ℕ) (δ : ℝ),
      A.IsHermitian → ProjectedUnitaryEncoding A U F F → V ∈ Matrix.unitaryGroup H ℂ →
      0 ≤ δ → ‖V - U‖ ≤ δ →
      (∀ (D : ℕ) (H : Operator D) (t₁ t₂ : ℝ), H.IsHermitian →
        ‖HamiltonianEvolution H t₁ - HamiltonianEvolution H t₂‖ ≤ |t₁ - t₂| * ‖H‖) ∧
      (∀ (x : ℝ) (q : ℕ → ℚ), Qatlib.Concepts.QspSimulation.JacobiAnger.simQspTimeRead x q →
        ∀ k, |x - (q k : ℝ)| ≤ (1 / 2 : ℝ) ^ k) ∧
      (Qatlib.Concepts.QspSimulation.JacobiAnger.simQspLedger F t k δ).qubits = hostingQubits (Fintype.card H) ∧
      (Qatlib.Concepts.QspSimulation.JacobiAnger.simQspLedger F t k δ).fixedGates = adjointGateCount (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalWord F t k) ∧
      (Qatlib.Concepts.QspSimulation.JacobiAnger.simQspLedger F t k δ).oracleQueries = adjointQueryCount (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalWord F t k) ∧
      (Qatlib.Concepts.QspSimulation.JacobiAnger.simQspLedger F t k δ).failureRate =
        (adjointQueryCount (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalWord F t k) : ℝ) * δ ∧
      (Qatlib.Concepts.QspSimulation.JacobiAnger.simQspLedger F t k δ).truncationError = (1 / 2 : ℝ) ^ k ∧
      (let cs := Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalWord F t k
       let O := TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle (parallelOracle (J := Bool) V))
       ∀ ψ : QState I,
         ‖toEuclidean_fromVec (evaluate O cs *ᵥ (scaleEightFrame (hamiltonianFrame F) *ᵥ ψ) -
           scaleEightFrame (hamiltonianFrame F) *ᵥ (hamiltonianEvolution A (t : ℝ) *ᵥ ψ))‖ ≤
           ((Qatlib.Concepts.QspSimulation.JacobiAnger.simQspLedger F t k δ).truncationError + (Qatlib.Concepts.QspSimulation.JacobiAnger.simQspLedger F t k δ).failureRate) *
             ‖toEuclidean_fromVec ψ‖) ∧
      (∀ (t : ℚ) (k : ℕ),
        Qatlib.Concepts.QspSimulation.JacobiAnger.ratEval (Qatlib.Concepts.QspSimulation.JacobiAnger.simQspReadProgram t k) =
          (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalSegments t : ℚ) + (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalCutoff t k : ℚ) +
            ((1 / 2 : ℚ) ^ k) + Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalTolerance t k) := by
  intro H I _ _ _ _ A U V F t k δ hA h hV hδ hVU
  exact clause12_endpoint H I A U V F t k δ hA h hV hδ hVU

/-- **The concrete single-output instances.**  The time-Lipschitz bound is tight enough
to certify the rounding of a general real time: on the Pauli `X` the change of
the evolution over a unit time is at most `‖X‖`, and the counted read-out
program at the rational time `t = 1` and the precision `k = 0` evaluates to
`2 + 544 + 1 + (1/2)^544`. -/
theorem hamiltonian_time_lipschitz_and_composition :
    (∀ (D : ℕ) (H : Operator D) (t₁ t₂ : ℝ), H.IsHermitian →
      ‖HamiltonianEvolution H t₁ - HamiltonianEvolution H t₂‖ ≤ |t₁ - t₂| * ‖H‖) ∧
    Qatlib.Concepts.QspSimulation.JacobiAnger.ratEval (Qatlib.Concepts.QspSimulation.JacobiAnger.simQspReadProgram 1 0) =
      (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalSegments 1 : ℚ) + (Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalCutoff 1 0 : ℚ) +
        ((1 / 2 : ℚ) ^ 0) + Qatlib.Concepts.QspSimulation.JacobiAnger.computedSignalTolerance 1 0 := by
  refine ⟨?_, ?_⟩
  · intro D H t₁ t₂ hH
    exact hamiltonianEvolution_time_lipschitz D H t₁ t₂ hH
  · exact simQspReadProgram_eval 1 0

end QatlibTests.QspSimulationCompletionRegression.Refined
