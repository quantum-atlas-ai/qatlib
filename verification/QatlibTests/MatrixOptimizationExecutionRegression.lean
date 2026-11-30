/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.RationalScan.Step2Scan.MatrixOptimizationAlgorithmsDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationDefs
public import QatlibTests.DualMixtureDensityInputCoreRegression
public import Qatlib.Concepts.SdpDuality.ConeSeparation.SharedMatrixOptimization
public import Qatlib.Concepts.DyadicOverlap.ArithLedger.MatrixOptimization
public import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimization

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.DyadicOverlap.ArithLedger
open QatlibTests.DualMixtureDensityInputCoreRegression.Qatlib.CertifiedStage.DualMixtureDensityInput.Regression
open QatlibTests.DualMixtureDensityInputCoreRegression
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.FairRandomBits.RationalReject
open Qatlib.Concepts.SdpDuality.ConeSeparation
open Qatlib.Concepts.SdpDuality.ConeSeparation.History
open Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G7
open Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G8
open Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9
open Qatlib.Concepts.SdpDuality.ConeSeparation.Step2Search
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridCounts
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.MpsAdaptation.MpsTransfer.Family
open Qatlib.Concepts.SdpDuality.ConeSeparation.Step2Scan
open Qatlib.Concepts.SdpMmwSolver.OracleError
open Qatlib.Concepts.SpectralReadout.PhaseReadout Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-!
# Strict consumer for the matrix-optimization construction

This is the strict regression for the matrix-optimization construction.  It
exercises the published endpoints on *concrete* finite inputs:

* a one-by-one positive definite Hermitian matrix (the identity), used for the
  log-input regime and for the commuting degeneration;
* a one-by-one positive **semidefinite** Hermitian matrix (the zero), used
  for the singular-kernel route, where no ordinary matrix logarithm exists;
* a two-by-two **non-commuting** Hermitian pair, used to show that the
  equality boundary of the Hermitian-input regime is exactly the commutation
  boundary and is not vacuous.

Every statement below is a *consumer* of the construction theorems: it reuses
the published FQNs and checks the concrete behaviour, it does not restate the
construction.
-/

namespace Qatlib.MmwOptimization

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option autoImplicit false

/-! ## §1 Concrete inputs -/

/-- The one-by-one identity as a Hermitian matrix: a positive definite input
of the log-input regime. -/
def sampleOne : HermitianMat (Fin 1) ℂ := ⟨1, Matrix.isHermitian_one⟩

/-- The one-by-one zero as a Hermitian matrix: a positive semidefinite input
whose kernel is the whole space, so no ordinary matrix logarithm exists. -/
def sampleZero : HermitianMat (Fin 1) ℂ := ⟨0, Matrix.isHermitian_zero⟩

/-- A two-by-two diagonal Hermitian matrix. -/
def sampleDiag : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 => if i = 0 then 1 else 2

/-- A two-by-two Hermitian matrix that does not commute with `sampleDiag`. -/
def sampleSwap : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then 0 else 1

/-! ## §2 Concrete facts about the inputs -/

/-- The sample identity is positive definite. -/
theorem sampleOne_posDef : sampleOne.mat.PosDef := Matrix.PosDef.one

/-- The sample zero is positive semidefinite. -/
theorem sampleZero_posSemidef : sampleZero.mat.PosSemidef := Matrix.PosSemidef.zero

/-- The sample identity commutes with itself. -/
theorem sampleOne_commute : Commute sampleOne.mat sampleOne.mat := Commute.refl _

/-- The sample zero commutes with every matrix. -/
theorem sampleZero_commute (M : Matrix (Fin 1) (Fin 1) ℂ) :
    Commute sampleZero.mat M := Commute.zero_left M

/-- The diagonal sample is Hermitian. -/
theorem sampleDiag_hermitian : sampleDiag.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sampleDiag]

/-- The swap sample is Hermitian. -/
theorem sampleSwap_hermitian : sampleSwap.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sampleSwap]

/-- The two samples do not commute: the product entry `(0,1)` is `1` on the
left and `2` on the right. -/
theorem sample_noncommute : ¬ Commute sampleDiag sampleSwap := by
  intro h
  have h' : sampleDiag * sampleSwap = sampleSwap * sampleDiag := h.eq
  have h01 : (sampleDiag * sampleSwap) 0 1 = 1 := by
    rw [Matrix.mul_apply]
    norm_num [sampleDiag, sampleSwap, Matrix.diag_apply, Fin.sum_univ_two]
  have h01' : (sampleSwap * sampleDiag) 0 1 = 2 := by
    rw [Matrix.mul_apply]
    norm_num [sampleDiag, sampleSwap, Matrix.diag_apply, Fin.sum_univ_two]
  have h12 : (1 : ℂ) = 2 := by
    have hcongr := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h'
    have hcongr' : (sampleDiag * sampleSwap) 0 1 = (sampleSwap * sampleDiag) 0 1 := hcongr
    rw [h01, h01'] at hcongr'
    exact hcongr'
  norm_num at h12

/-! ## §3 The Golden–Thompson log/equality boundary -/

/-- **The log-input regime, on the concrete positive definite input.**
The endpoint is the published conjunction, and the sample satisfies its
log-input limb. -/
theorem sample_logInput :
    gtLogInputBoundary sampleOne sampleOne :=
  gt_logInput_boundary sampleOne sampleOne sampleOne_posDef sampleOne_posDef

/-- **The commuting degeneration.**  Commuting positive definite inputs give
the Hermitian-input equality on the logarithms. -/
theorem sample_commuting :
    gtLogInputBoundary sampleOne sampleOne ∧
      gtEqualityBoundary (spectralLog sampleOne) (spectralLog sampleOne) :=
  gt_logInput_commuting sampleOne sampleOne sampleOne_posDef sampleOne_posDef
    sampleOne_commute

/-- **The Hermitian-input regime, on the non-commuting sample.**  The gap
is nonnegative and the two exponential traces do *not* agree, because the
inputs do not commute. -/
theorem sample_noncommuting :
    0 ≤ gtHermitianGap sampleDiag sampleSwap ∧ ¬ gtEqualityBoundary sampleDiag sampleSwap := by
  have h := gt_hermitian_equality_boundary sampleDiag sampleSwap
    sampleDiag_hermitian sampleSwap_hermitian
  refine ⟨h.1, fun hcontra => ?_⟩
  exact sample_noncommute (h.2.mp hcontra)

/-- **The singular-kernel route.**  On the semidefinite input the genuine
infimum of the regularization objective is nonnegative and bounded by
`Re tr(AB)`; no ordinary matrix logarithm is used. -/
theorem sample_psd :
    0 ≤ psdRegularizedInfimum sampleZero sampleOne ∧
      psdRegularizedInfimum sampleZero sampleOne ≤
        (Matrix.trace (sampleZero.mat * sampleOne.mat)).re :=
  ⟨gt_psd_infimum_nonneg sampleZero sampleOne,
    gt_psd_infimum_le_product sampleZero sampleOne sampleZero_posSemidef
      sampleOne_posDef.posSemidef⟩

/-- **The commuting degeneration on the singular-kernel route.**  For the
commuting semidefinite pair the genuine infimum is exactly `Re tr(AB)`. -/
theorem sample_psd_commuting :
    psdRegularizedInfimum sampleZero sampleOne =
      (Matrix.trace (sampleZero.mat * sampleOne.mat)).re :=
  gt_psd_commuting_infimum sampleZero sampleOne sampleZero_posSemidef
    sampleOne_posDef.posSemidef (sampleZero_commute sampleOne.mat)

/-- **The zero-dimensional degeneration.** -/
theorem sample_zeroDim :
    gtEqualityBoundary (0 : Matrix (Fin 0) (Fin 0) ℂ) (0 : Matrix (Fin 0) (Fin 0) ℂ) ∧
      Commute (0 : Matrix (Fin 0) (Fin 0) ℂ) (0 : Matrix (Fin 0) (Fin 0) ℂ) :=
  gt_zero_dimensional _ _ (Matrix.isHermitian_zero) (Matrix.isHermitian_zero)

/-- **The published endpoint.**  The endpoint proposition of the construction is
the conjunction of the eight limbs above; the sample instantiates the
log-input and the commuting limbs of it. -/
theorem endpoint_on_sample :
    (∀ (n : ℕ) (A B : HermitianMat (Fin n) ℂ),
      A.mat.PosDef → B.mat.PosDef →
      gtLogInputBoundary A B) ∧
    (∀ (n : ℕ) (A B : HermitianMat (Fin n) ℂ),
      A.mat.PosDef → B.mat.PosDef → Commute A.mat B.mat →
      gtLogInputBoundary A B ∧ gtEqualityBoundary (spectralLog A) (spectralLog B)) :=
  ⟨clause21_endpoint.1, clause21_endpoint.2.2.2.2.2.2.1⟩


/-! ## §4 The actual measurement bridge -/

/-- The zero operator on the one-dimensional register, as a Hermitian matrix. -/
def sampleZeroH : HermitianMat (Fin 1) ℂ := ⟨0, Matrix.isHermitian_zero⟩

/-- The identity of the one-dimensional register, as a Hermitian matrix. -/
def sampleOneH : HermitianMat (Fin 1) ℂ := ⟨1, Matrix.isHermitian_one⟩

/-- A concrete two-outcome POVM on the one-dimensional register: the outcome
`0` is the zero operator and the outcome `1` is the identity. -/
def samplePovm : POVM (Fin 2) (Fin 1) where
  mats := fun o => if o = 0 then sampleZeroH else sampleOneH
  nonneg o := by
    by_cases ho : o = 0
    · rw [ite_eq_left ho]
      exact le_rfl
    · rw [ite_eq_right ho]
      exact (HermitianMat.zero_le_iff).2 Matrix.PosSemidef.one
  normalized := by
    simp [Fin.sum_univ_succ]
    apply HermitianMat.ext
    show (0 : Matrix (Fin 1) (Fin 1) ℂ) + (1 : Matrix (Fin 1) (Fin 1) ℂ)
        = (1 : Matrix (Fin 1) (Fin 1) ℂ)
    simp

/-- The decoded payoff function of the sample round: the outcome `0` scores
zero and the outcome `1` scores one. -/
def sampleScore : Fin 2 → ℝ := fun o => if o = 0 then 0 else 1

/-- The sample round: the POVM above, the maximally mixed state of the
one-dimensional register, and the decoded scores above. -/
def sampleRound : MmwRound 2 1 where
  Λ := samplePovm
  ρ := 1
  hρ := ⟨Matrix.PosSemidef.one, by simp⟩
  f := sampleScore
  hf := by
    intro o
    by_cases ho : o = 0
    · simp [sampleScore, ho]
    · simp [sampleScore, ho]

/-- **The actual Born law of the sample round.**  The outcome `0` never
happens and the outcome `1` always happens: the law really is the law of the
instrument that was presented. -/
theorem sample_law :
    (sampleRound.law).prob 0 = 0 ∧ (sampleRound.law).prob 1 = 1 := by
  constructor
  · unfold MmwRound.law
    rw [Qatlib.Concepts.SdpDuality.ConeSeparation.povmLaw_prob]
    simp [sampleRound, samplePovm, sampleZeroH, sampleOneH]
  · unfold MmwRound.law
    rw [Qatlib.Concepts.SdpDuality.ConeSeparation.povmLaw_prob]
    simp [sampleRound, samplePovm, sampleZeroH, sampleOneH]

/-- **The per-round bridge on the sample round.**  The mean of the
record read off the actual Born law is the actual payoff of the round. -/
theorem sample_record_mean :
    (sampleRound.law).expect sampleRound.f = sampleRound.actualPayoff :=
  mmwRound_record_mean sampleRound

/-- **The bounded observation on the sample round.**  The observable
that is really measured is a PSD unit-norm operator. -/
theorem sample_psd_unit :
    sampleRound.observable.PosSemidef ∧ ‖sampleRound.observable‖ ≤ 1 :=
  mmwRound_record_psd_unit sampleRound

/-- **The published endpoint.**  The endpoint proposition of the construction
carries the per-round bridge, the bounded observation, the run-level bridge
and the joint ledger. -/
theorem matrix_weight_update_and_payoff :
    (∀ (O D : ℕ) (r : MmwRound O D),
      (r.law).expect r.f = r.actualPayoff) ∧
    (∀ (O D : ℕ) (r : MmwRound O D),
      r.observable.PosSemidef ∧ ‖r.observable‖ ≤ 1) :=
  ⟨clause23_endpoint.1, clause23_endpoint.2.1⟩

/-! ## §5 The Step-2 search on a concrete execution -/

/-- The single constraint matrix of the sample search: the identity of the
one-dimensional register. -/
def sampleSearchA : Fin 1 → Operator 1 := fun _ => 1

/-- The single objective matrix of the sample search. -/
def sampleSearchCv : Operator 1 := 1

/-- The state of the sample search: the identity of the one-dimensional
register, which is a density operator. -/
def sampleSearchρ : Operator 1 := 1

/-- The executed Step-2 search: one candidate, one draw per cell, one
observation per draw, one sparsification index.  Every recorded quantity is
one, so the sample concentrates exactly. -/
def sampleSearch : Step2Search 1 1 1 1 1 1 where
  law := fun _ _ => 1
  draws := fun _ _ _ => 0
  measA := fun _ _ _ _ => 1
  measC := fun _ _ _ => 1
  idx := fun _ _ _ => 0

/-- The trace of the identity of the one-dimensional register. -/
theorem sampleTrace_one : (Matrix.trace ((1 : Operator 1) * (1 : Operator 1))).re = 1 := by
  rw [Matrix.mul_one, Matrix.trace_fin_one]
  show ((1 : Operator 1) 0 0).re = 1
  simp

/-- **The unified good event of the sample search.**  For *any* cost
vector of the form `c` on the single constraint, the sample search satisfies
the good event: the empirical cost mean tracks the law mean exactly, the
empirical payoff mean tracks the law mean exactly, every per-index estimate
tracks the true payoff exactly, the cell estimate tracks the true cell payoff
exactly, and the two scaled-payoff macros coincide. -/
theorem sampleSearch_goodEvent (c : ℝ) :
    step2GoodEvent sampleSearch (fun _ => c) sampleSearchA sampleSearchCv sampleSearchρ
      (3:ℝ) 1 (1:ℝ) (1/1000) := by
  refine ⟨?_, ?_⟩
  · intro k N
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [sampleSearch]
      norm_num
    · simp [sampleSearch, Step2Search.estA]
      norm_num
    · intro i
      simp [sampleSearch, sampleSearchA, sampleSearchρ]
      norm_num
    · simp [sampleSearch, Step2Search.estC, sampleSearchCv, sampleSearchρ]
      norm_num
    · have heq : sdpScaledSparsifiedPayoff 1 1 1 sampleSearchA sampleSearchCv (3:ℝ)
          (Step2Search.gridMass 1 N) (sampleSearch.idx k N)
        = sourceScaledPayoff sampleSearchA sampleSearchCv (3:ℝ)
            (sampleSearch.roundVector 1 k N) := by
        unfold sdpScaledSparsifiedPayoff sourceScaledPayoff Step2Search.roundVector
        simp only [sampleSearch, sampleSearchA, Fin.sum_univ_one, Nat.cast_one, inv_one,
          one_smul, mul_one]
      rw [heq, sub_self, norm_zero]
      norm_num
  · intro k
    refine ⟨?_, ?_⟩
    · intro i
      simp [sampleSearch]
    · simp [sampleSearch]

/-- The sample candidate is **accepted** at the last cell of the grid: its
cell estimate clears the threshold and its cost mean is inside the width
budget. -/
theorem sampleSearch_accepts :
    sampleSearch.accepts (fun _ => (1:ℝ)) (3:ℝ) (1:ℝ) 1 (1/1000) 0 (0 : Fin 1) := by
  norm_num [Step2Search.accepts, sampleSearch, Step2Search.estA, Step2Search.estC,
    Step2Search.gridMass, Fin.sum_univ_one]

/-- The same candidate is **rejected** when the constraint costs ten: the
payoff test still passes, but the width budget does not.  This is the
no-output execution. -/
theorem sampleSearch_rejects :
    ∀ (k : Fin 1) (N : Fin 1),
      ¬ sampleSearch.accepts (fun _ => (10:ℝ)) (3:ℝ) (1:ℝ) 1 (1/1000) k N := by
  intro k N h
  norm_num [Step2Search.accepts, sampleSearch, Step2Search.estA, Step2Search.estC,
    Step2Search.gridMass, Fin.sum_univ_one] at h

/-- **The width side of the selection contract on the sample search.**
The accepted candidate's round vector pays at most the source's width budget
against the cost vector. -/
theorem sample_width :
    (∑ i, (fun _ => (1:ℝ)) i * sampleSearch.roundVector 1 0 (0 : Fin 1) i)
      ≤ sdpSampledWidthBudget (3:ℝ) (1:ℝ) 1 (1/1000) := by
  refine clause16_width_side sampleSearch (fun _ => (1:ℝ)) sampleSearchA sampleSearchCv
    sampleSearchρ (3:ℝ) 1 (1:ℝ) (1/1000) 0 (0 : Fin 1)
    (sampleSearch_goodEvent 1) sampleSearch_accepts ?_ ?_ (by norm_num) (by norm_num)
  · norm_num [Step2Search.gridMass]
  · norm_num [Step2Search.gridMass]

/-- **The separation side of the selection contract on the sample
search.**  The same round vector pays at least the cell estimate minus the
good-event slack `3α(κ+ν)`. -/
theorem sample_separation :
    sampleSearch.estC 0 (0 : Fin 1) - 3 * (3:ℝ) * (1 + 1/1000)
      ≤ ∑ i, (sampleSearch.roundVector 1 0 (0 : Fin 1) i)
          * (Matrix.trace (sampleSearchA i * sampleSearchρ)).re := by
  refine clause16_separation_side sampleSearch (fun _ => (1:ℝ)) sampleSearchA sampleSearchCv
    sampleSearchρ (3:ℝ) 1 (1:ℝ) (1/1000) 0 (0 : Fin 1)
    (sampleSearch_goodEvent 1) sampleSearch_accepts ?_ ?_ (by norm_num) (by norm_num)
  · norm_num [Step2Search.gridMass]
  · norm_num [Step2Search.gridMass]

/-- **The no-output consequence on the concrete execution.**  On the good
event, the random no-output of the costly execution forces the candidate's
own law above the width budget. -/
theorem sample_no_output :
    ∑ i, sampleSearch.law 0 i * (fun _ => (10:ℝ)) i
      > 3 / Step2Search.gridMass 1 (0 : Fin 1) := by
  have hgood : step2GoodEvent sampleSearch (fun _ => (10:ℝ)) sampleSearchA sampleSearchCv
      sampleSearchρ (3:ℝ) 1 (1:ℝ) (1/1000) := sampleSearch_goodEvent 10
  have hno : sampleSearch.noOutput (fun _ => (10:ℝ)) (3:ℝ) (1:ℝ) 1 (1/1000) := by
    intro k' N'
    exact sampleSearch_rejects k' N'
  refine clause16_no_output_cost sampleSearch (fun _ => (10:ℝ)) sampleSearchA sampleSearchCv
    sampleSearchρ (3:ℝ) 1 (1:ℝ) (1/1000) hgood hno 0 (0 : Fin 1) ?_
  norm_num [sampleSearch, Step2Search.estA, Step2Search.estC, Step2Search.gridMass,
    Fin.sum_univ_one]

/-- **The corrected direction on the concrete execution.**  The corrected
no-cheap-separator statement and its cheap-direction reading coincide. -/
theorem sample_corrected :
    Qatlib.Concepts.SdpDuality.ConeSeparation.correctedNoCheapSeparator sampleSearchA sampleSearchCv
        (fun _ => (1:ℝ)) sampleSearchρ (3:ℝ) (1:ℝ) (1/6) ↔
      step2CheapSeparator sampleSearchA sampleSearchCv (fun _ => (1:ℝ)) sampleSearchρ
        (3:ℝ) (1:ℝ) (1/6) :=
  clause16_corrected_direction sampleSearchA sampleSearchCv (fun _ => (1:ℝ)) sampleSearchρ
    (3:ℝ) (1:ℝ) (1/6)

/-- **The preserved boundary on the fixed instance.**  The universal
corrected no-cheap-separator statement is false on the fixed `G8` execution:
that execution satisfies the good event and never accepts. -/
theorem sample_boundary :
    ¬ Qatlib.Concepts.SdpDuality.ConeSeparation.correctedNoCheapSeparator
        Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G8.A0 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G8.Cv0 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G8.b0 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G8.ρ8 (3:ℝ) (1:ℝ) (1/6) :=
  clause16_refuted_boundary

/-! ## §6 The width-slack bridge on concrete numbers -/

/-- **The bridge identity on concrete numbers.** -/
theorem sample_bridge :
    Qatlib.Concepts.RationalScan.Step2Scan.widthSampled (3:ℝ) (1:ℝ) (1/6) = Qatlib.Concepts.RationalScan.Step2Scan.widthExact (3:ℝ) + Qatlib.Concepts.RationalScan.Step2Scan.widthBridgeSlack (3:ℝ) (1:ℝ) (1/6) ∧
      Qatlib.Concepts.RationalScan.Step2Scan.widthBridgeSlack (3:ℝ) (1:ℝ) (1/6) = exactWidthSlack (3:ℝ) (1:ℝ) (1/6) ∧
      Qatlib.Concepts.RationalScan.Step2Scan.separationSlack (3:ℝ) (1/6) = 2 * (3:ℝ) * (1/6) ∧
      sourcePayoffTarget 1 sampleSearchCv sampleSearchρ (3:ℝ) (1/6)
        = (Matrix.trace (sampleSearchCv * sampleSearchρ)).re - 2 * (3:ℝ) * (1/6) :=
  width_bridge_identity sampleSearchCv sampleSearchρ (3:ℝ) (1:ℝ) (1/6)

/-- **The rescaling transport on a concrete certificate.**  The relaxed
width `α(1+2Rε)` and the exact width `α` are interchangeable after the
rescaling, and the rescaled certificate really does obey the exact width. -/
theorem sample_rescale :
    Qatlib.Concepts.RationalScan.Step2Scan.certificateObjective 1 (fun _ => (1:ℝ))
        (fun _ => (1:ℝ) / (1 + 2 * (1:ℝ) * (1/6))) ≤ Qatlib.Concepts.RationalScan.Step2Scan.widthExact (3:ℝ) ↔
      Qatlib.Concepts.RationalScan.Step2Scan.certificateObjective 1 (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
        ≤ Qatlib.Concepts.RationalScan.Step2Scan.widthSampled (3:ℝ) (1:ℝ) (1/6) :=
  width_rescale_transport (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (3:ℝ) (1:ℝ) (1/6) (by norm_num)

/-- **The source budget bridge on the sampled windows.** -/
theorem sample_budget :
    sdpSampledWidthBudget (3:ℝ) (1:ℝ) (1/100) (1/1000)
        = Qatlib.Concepts.RationalScan.Step2Scan.widthSampled (3:ℝ) (1:ℝ) (1/100 + 1/1000) ∧
      sdpSampledSeparationSlack (3:ℝ) (1/100) (1/1000)
        = Qatlib.Concepts.RationalScan.Step2Scan.separationSlack (3:ℝ) (1/100 + 1/1000) ∧
      Qatlib.Concepts.RationalScan.Step2Scan.widthSampled (3:ℝ) (1:ℝ) (1/100 + 1/1000)
        = Qatlib.Concepts.RationalScan.Step2Scan.widthExact (3:ℝ) + Qatlib.Concepts.RationalScan.Step2Scan.widthBridgeSlack (3:ℝ) (1:ℝ) (1/100 + 1/1000) :=
  clause17_source_budget_bridge (3:ℝ) (1:ℝ) (1/100) (1/1000)

/-! ## §7 The actual dual-mixture sampling receipt -/

/-- A concrete dual mixture: one offset component of mass one and one round
component of weight one, sampled from the fixed `G9` laws. -/
noncomputable def sampleReceipt : DualMixtureReceipt 2 1 where
  j₀ := 0
  a := 1
  μ := Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0
  q := Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.q0
  L := dualMixtureScale 1 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0
  w := dualMixtureWeights 1 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0

/-- **The mixture identity on the concrete mixture.** -/
theorem sample_mixture :
    0 < dualMixtureScale (1:ℝ) Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0 ∧
      (∀ i, dualMixtureVector (0 : Fin 2) (1:ℝ) Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.q0 i
        = dualMixtureScale (1:ℝ) Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0
          * dualMixtureLaw (0 : Fin 2) (1:ℝ) Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.q0 i) ∧
      IsWeighting (dualMixtureWeights (1:ℝ) Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0) := by
  have h := dual_mixture_identity (0 : Fin 2) (1:ℝ) Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.q0
    (fun t => by norm_num [Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0]) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The receipt transport on the concrete receipt.**  The receipt
carries the source's dual mixture law, its unnormalised certificate, and the
weighting of the finite mixture. -/
theorem sample_receipt :
    sampleReceipt.law
        = dualMixtureLaw sampleReceipt.j₀ sampleReceipt.a sampleReceipt.μ sampleReceipt.q ∧
      sampleReceipt.vector
        = dualMixtureVector sampleReceipt.j₀ sampleReceipt.a sampleReceipt.μ sampleReceipt.q ∧
      IsWeighting (dualMixtureWeights sampleReceipt.a sampleReceipt.μ) ∧
      sampleReceipt.law
        = Qatlib.Concepts.SdpDuality.ConeSeparation.mixtureLaw (dualMixtureWeights sampleReceipt.a sampleReceipt.μ)
          (fun k : Fin (1 + 1) =>
            Fin.cases (motive := fun _ : Fin (1 + 1) => Fin 2 → ℝ)
              (fun i => if i = sampleReceipt.j₀ then (1:ℝ) else 0) sampleReceipt.q k) := by
  exact clause18_receipt_transport sampleReceipt (by norm_num [sampleReceipt, Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0])
    (fun t => by norm_num [sampleReceipt, Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0]) (by norm_num)

/-- **The measured value of the concrete mixture.** -/
theorem sample_value :
    dualMixtureLaw (0 : Fin 2) (1:ℝ) Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.q0 1 = (1:ℝ) / 3 :=
  Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.dualMixtureLaw_q0_one

/-- **The preserved finite-tree obstruction on the concrete mixture.**
The concrete mixture is the actual law of the source, and it is *not* the law
of any finite fair-bit tree. -/
theorem sample_finite_tree :
    ¬ ∃ (choose : SamplerTree (Fin 2)),
        treeRealizes (dualMixtureLaw (0 : Fin 2) (1:ℝ) Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.q0) choose :=
  dual_mixture_finite_tree_obstruction

/-! ## §8 The budget and scale same-run transport -/

/-- The zero constraint matrix of the one-dimensional register: a Hermitian
matrix of operator norm at most one. -/
def sampleZeroOp : Operator 1 := 0

/-- **The Lemma-2 rescale transport on a concrete instance.**  The
rescaling witness exists and is legal: it carries the feasible set into the
exact one. -/
theorem zero_operator_rescale :
    ∃ S : Lemma2Rescale (fun _ : Fin 1 => sampleZeroOp) (fun _ => (1:ℝ)),
      S.legal ∧
      (∀ σ : Operator 1, IsDensityOperator σ →
        (∀ _i : Fin 1, (Matrix.trace (sampleZeroOp * σ)).re ≤ 1) →
          (∀ _i : Fin 1, (Matrix.trace (sampleZeroOp * σ)).re ≤ S.bp _i)) := by
  obtain ⟨S, hlegal, h1, _, _, _⟩ :=
    clause27_rescale_transport 1 1 (fun _ : Fin 1 => sampleZeroOp) sampleZeroOp
      (fun _ => (1:ℝ)) (3:ℝ) (1:ℝ) (1/6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _i : Fin 1 => ⟨Matrix.isHermitian_zero, by simp [sampleZeroOp]⟩)
      ⟨Matrix.isHermitian_zero, by simp [sampleZeroOp]⟩ (fun _i : Fin 1 => by norm_num)
  exact ⟨S, hlegal, h1⟩

/-- Three concrete bisection calls of one run, each spending one unit of
failure mass and one unit of error mass. -/
def sampleSpend : Fin 3 → BisectionBudget :=
  fun _ => { calls := 1, failMass := 1, errorMass := 1 }

/-- The rescaling ledger of that run: three calls, three units of failure mass
and three units of error mass. -/
noncomputable def sampleLedger : rescaleLedger where
  α := 3
  R := 1
  δ := 1/6
  calls := 3
  failMass := 3
  errorMass := 3

/-- **The bisection budget of the concrete run.**  The ledger's own
budget is the budget that is charged, and the per-call allocations of the
three actual calls sum inside it. -/
theorem sample_ledger :
    (∑ i : Fin 3, (sampleSpend i).failMass ≤ sampleLedger.failMass) ∧
      (∑ i : Fin 3, (sampleSpend i).errorMass ≤ sampleLedger.errorMass) ∧
      sampleLedger.budget = ⟨3, sampleLedger.failMass, sampleLedger.errorMass⟩ := by
  refine clause19_bisection_ledger sampleSpend sampleLedger (by norm_num) rfl ?_
  intro i
  norm_num [BisectionBudget.legal, sampleSpend, sampleLedger]

/-- **The preserved bisection boundary.**  The source's bound on the
number of bisection calls is false as stated. -/
theorem equal_spend_does_not_imply_joint_budget :
    ¬ (∀ (R δ : ℝ) (N : ℕ) (guess : Fin N → ℝ) (spend : Fin N → BisectionBudget)
        (totalFail totalError : ℝ),
      (∀ i, (spend i).legal (totalFail / N) (totalError / N)) →
      (∑ i : Fin N, (spend i).failMass ≤ totalFail) ∧
      (∑ i : Fin N, (spend i).errorMass ≤ totalError) ∧
      (∀ i, guess i = 0 ∨ guess i = 2 * R ∨ guess i ≤ 0 →
        (spend i).errorMass ≤ totalError / N) ∧
      N ≤ 2 * Nat.ceil (Real.log (4 * R / δ) / Real.log 2) + 2) :=
  clause27_bisection_boundary

/-! ## §9 The compiled run on concrete steps -/

/-- One concrete controlled access: the `(0,0)` entry query of the single
constraint matrix of the sample search. -/
def sampleQuery : QueryDesc := .entry 1 1 sampleSearchA 0 0 0

/-- The matrix-exponential step of the sample compiled run. -/
def sampleStep1 : MmwCompiledStep :=
  .matrixExp [sampleQuery] { queries := 2, gates := 3, bitTime := 5, peakSpace := 4 }

/-- The random-rejection step of the sample compiled run. -/
def sampleStep2 : MmwCompiledStep :=
  .rejection [] { queries := 1, gates := 1, bitTime := 2, peakSpace := 7 }

/-- The sample compiled run: the two steps above, in execution order. -/
def sampleSteps : List MmwCompiledStep := [sampleStep1, sampleStep2]

/-- **The complete base cost of the sample run.**  The bit-time, the
query count and the gate count are the sums of the steps' costs, and the peak
workspace is the maximum of the steps' peaks. -/
theorem sample_cost :
    (MmwCompiledRun.cost sampleSteps).bitTime = 7 ∧
      (MmwCompiledRun.cost sampleSteps).queries = 3 ∧
      (MmwCompiledRun.cost sampleSteps).gates = 4 ∧
      (MmwCompiledRun.cost sampleSteps).peakSpace = 7 := by
  norm_num [MmwCompiledRun.cost, MmwCompiledStep.cost, sampleSteps, sampleStep1, sampleStep2]

/-- **The controlled accesses of the sample run.**  Exactly the accesses
of the steps are issued, in execution order. -/
theorem sample_accesses :
    MmwCompiledRun.accesses sampleSteps = [sampleQuery] := by
  norm_num [MmwCompiledRun.accesses, MmwCompiledStep.accesses, sampleSteps, sampleStep1,
    sampleStep2]

/-- **The fair bits of the sample run.**  Exactly one fair bit is
consumed, by the single random rejection step. -/
theorem sample_fair_bits :
    MmwCompiledRun.fairBits sampleSteps
        = (sampleSteps.filter (fun s => match s with
            | .rejection _ _ => true
            | _ => false)).length ∧
      MmwCompiledRun.fairBits sampleSteps ≤ sampleSteps.length ∧
      MmwCompiledRun.fairBits sampleSteps = 1 := by
  obtain ⟨h1, h2⟩ := clause28_fair_bits sampleSteps
  refine ⟨h1, h2, ?_⟩
  norm_num [MmwCompiledRun.fairBits, sampleSteps, sampleStep1, sampleStep2]

/-- **The fixed gate set of the sample run.** -/
theorem sample_fixed_gates :
    MmwCompiledRun.usesFixedGates sampleSteps :=
  clause28_fixed_gates sampleSteps

/-- **The backend ledger of the sample run.**  The ledger charges the
same bit-time and peak workspace as the compiled run, records the same fair
bits, and its paid calls are the compiled steps in execution order. -/
theorem compiled_mmw_sample_ledger :
    (MmwCompiledRun.ledger sampleSteps 1).bitTime = (MmwCompiledRun.cost sampleSteps).bitTime ∧
      (MmwCompiledRun.ledger sampleSteps 1).peakQubits
        = (MmwCompiledRun.cost sampleSteps).peakSpace ∧
      (MmwCompiledRun.ledger sampleSteps 1).fairBits = 1 ∧
      (MmwCompiledRun.ledger sampleSteps 1).calls.length = sampleSteps.length :=
  clause28_ledger_agreement sampleSteps 1


end Qatlib.MmwOptimization

/-! Consumer of the actual dual output: two rounds of masses 1 and 3, offset `1/3`,
with genuine fair bits, queries, and Born measurements. -/
namespace Qatlib.Stage.MatrixOptimization.Regression

open scoped ENNReal Classical

def roundProgram (t : Fin 2) : HybridProgram 2 (Fin 2) :=
  if t = 0 then .bit (.ret 0) (.ret 1)
  else .step .query (.measure 2 id (fun i => .ret i))

noncomputable def samplers : Family 2 2 2 where
  program := roundProgram
  legal := by
    intro t
    unfold roundProgram
    split_ifs
    · exact ⟨trivial,trivial⟩
    · exact fun _ => trivial
  oracle := 1
  oracle_unitary := one_mem _
  state := outerProduct (Ket (0 : Fin 2))
  density := Qatlib.Foundations.PureStateMath.BornBridge.isDensityOperator_outerProduct (normalized_ket _)

theorem first_round (i : Fin 2) : samplers.realOutput 0 i = 1/2 := by
  rw [Family.realOutput, Family.output_pure_eval samplers (Ket (0 : Fin 2)) rfl]
  fin_cases i <;> norm_num [samplers, roundProgram, HybridProgram.eval,
    branchMass, MeasureProb, bornProb_ket, Fin.sum_univ_two]

theorem second_round (i : Fin 2) : samplers.realOutput 1 i = if i = 0 then 1 else 0 := by
  rw [Family.realOutput, Family.output_pure_eval samplers (Ket (0 : Fin 2)) rfl]
  fin_cases i <;> norm_num [samplers, roundProgram, HybridProgram.eval,
    branchMass, MeasureProb, Collapse, Qatlib.Foundations.PureStateMath.Ket, BornProb,
    ApplyGate, Projector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def masses : Fin 2 → ℚ := ![1,3]
def weights : Fin 3 → ℕ := ![2,3,9]

theorem generated_weights : intWeights (selectorMasses 2 (1/3) masses) = weights := by
  decide +kernel

theorem positive_weights : 0 < weightTotal weights := by decide +kernel
theorem capacity_weights : weightTotal weights ≤ 2^4 := by decide +kernel

noncomputable def outputLaw : PMF (Fin 2) :=
  (((samplers.withOffset 0).stopped weights 4 positive_weights capacity_weights).map
    (samplers.withOffset 0).value)

theorem actual_output_one : (outputLaw 1).toReal = 3/28 := by
  rw [outputLaw, Family.stopped_real]
  norm_num [Fin.sum_univ_succ, weights, weightTotal, Family.realOutput,
    Family.withOffset_zero, Family.withOffset_succ, PMF.pure_apply,
    first_round, second_round]
  norm_num [← show ∀ t i, samplers.realOutput t i = (samplers.output t i).toReal from
    fun _ _ => rfl, first_round, second_round]

theorem actual_output_zero : (outputLaw 0).toReal = 25/28 := by
  rw [outputLaw, Family.stopped_real]
  norm_num [Fin.sum_univ_succ, weights, weightTotal, Family.realOutput,
    Family.withOffset_zero, Family.withOffset_succ, PMF.pure_apply,
    first_round, second_round]
  norm_num [← show ∀ t i, samplers.realOutput t i = (samplers.output t i).toReal from
    fun _ _ => rfl, first_round, second_round]

theorem timeout_one_trial :
    (((samplers.withOffset 0).capped weights 4 1).map
      (samplers.withOffset 0).cappedValue) none = 1/8 := by
  rw [Family.capped_none _ weights 4 1 capacity_weights]
  have hr : rationalRejectMass weights 4 ^ 1 ≠ ⊤ := by
    simp only [pow_one, rationalRejectMass, coinRejectMass]
    exact ENNReal.div_ne_top (by simp) (by norm_num)
  apply (ENNReal.toReal_eq_toReal_iff' hr (by finiteness)).mp
  norm_num [rationalRejectMass, coinRejectMass, weights, weightTotal, Fin.sum_univ_succ,
    ENNReal.toReal_div]

theorem same_actual_program :
    ((samplers.withOffset 0).cappedProgram weights 4 1).eval 1 (Ket (0 : Fin 2))
      (fun j φ => branchMass φ * if j = some 1 then 1 else 0) =
      ((((samplers.withOffset 0).capped weights 4 1).map
        (samplers.withOffset 0).cappedValue) (some 1)).toReal :=
  Family.cappedProgram_receipt (samplers.withOffset 0) (Ket (0 : Fin 2)) rfl weights 4 1 1

theorem source_vector :
    dualVector samplers 0 (1/3) (fun t => (masses t : ℝ)) 0 = 25/12 ∧
    dualVector samplers 0 (1/3) (fun t => (masses t : ℝ)) 1 = 1/4 := by
  norm_num [dualVector, Fin.sum_univ_two, masses, first_round, second_round]

theorem complete_nonempty_consumer :
    let w := intWeights (selectorMasses 2 (1/3) masses)
    0 < weightTotal w ∧
      ∀ fuel, ((samplers.withOffset 0).cappedProgram w (blockWidth w) fuel).Legal := by
  obtain ⟨hW, _, _, _, hf, _, _⟩ := Qatlib.Concepts.DyadicOverlap.ArithLedger.stopped_dual_output_law_and_read_cost samplers 0 (by decide) (1/3) masses
    (by norm_num) (by intro t; fin_cases t <;> norm_num [masses])
  exact ⟨hW, fun fuel => (hf fuel).1⟩

theorem zero_round_mass_allowed :
    0 < weightTotal (intWeights (selectorMasses 2 (1/3) (fun _ => 0))) :=
  (intWeights_normalization _ (selectorMasses_nonneg _ _ (by norm_num) (by simp))
    (selectorMasses_pos (by decide) _ _ (by norm_num) (by simp))).1

theorem offset_weight_one_seventh :
    (weights 0 : ℝ) / (weightTotal weights : ℝ) = 1/7 := by
  norm_num [weights, weightTotal, Fin.sum_univ_succ]

theorem rejected_word :
    (weightedSampler weights 4 1).run [true,true,true,true] =
      (.ret (.inr (4,3),1),4) := by
  rfl

theorem accepted_offset_word :
    (weightedSampler weights 4 1).run [false,false,false,false] =
      (.ret (.inl (0,4,1),1),4) := by
  rfl

theorem timeout_keeps_actual_reads :
    (samplers.withOffset 0).cappedCounts (.inr ((.inr (4,3),1),4)) =
      (⟨0,0,0,4⟩ : HybridCounts) := rfl

noncomputable def history : Qatlib.Concepts.SdpDuality.ConeSeparation.History 2 2 2 1 3 1 1 1 where
  samplers := samplers
  records := fun t => {
    law := fun _ => samplers.realOutput t
    draws := fun _ _ _ => 0
    measA := fun _ _ _ _ => 0
    measC := fun _ _ _ => 0
    idx := fun _ _ _ => 0 }
  candidate := fun _ => 0
  massIndex := fun t => if t = 0 then 0 else 2
  law_eq := fun _ _ => rfl

theorem history_masses : history.masses 1 = masses := by
  funext t
  fin_cases t <;> norm_num [history, Qatlib.Concepts.SdpDuality.ConeSeparation.History.masses, masses]

theorem source_certificate_same_history :
    Qatlib.Concepts.SdpDuality.ConeSeparation.sdpDualCertificate
      2 (2/3) 1 1 0 (history.rounds 1) 2 0 = 25/12 := by
  have h := Qatlib.Concepts.SdpDuality.ConeSeparation.History.certificate_eq history (ε := 1) (δ := 2/3) (α := 1) (R := 1) 0 0
  norm_num at h
  rw [h, history_masses]
  norm_num [history, dualVector, Fin.sum_univ_two, masses, first_round, second_round]

theorem actual_component_query :
    (samplers.program 1).evalCounts 1 (Ket (0 : Fin 2)) HybridCounts.zero
      (fun _ φ c => branchMass φ * (c.queries : ℝ)) = 1 := by
  norm_num [samplers, roundProgram, HybridProgram.evalCounts, HybridCounts.plus,
    HybridCounts.zero, branchMass, MeasureProb, Collapse, Qatlib.Foundations.PureStateMath.Ket,
    BornProb, ApplyGate, Projector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem actual_component_measurement :
    (samplers.program 1).evalCounts 1 (Ket (0 : Fin 2)) HybridCounts.zero
      (fun _ φ c => branchMass φ * (c.measurements : ℝ)) = 1 := by
  norm_num [samplers, roundProgram, HybridProgram.evalCounts, HybridCounts.plus,
    HybridCounts.zero, branchMass, MeasureProb, Collapse, Qatlib.Foundations.PureStateMath.Ket,
    BornProb, ApplyGate, Projector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem actual_mixture_query :
    (CostedLaw.expectation
      ((samplers.withOffset 0).stopped weights 4 positive_weights capacity_weights)
      (fun z => (((((samplers.withOffset 0).program z.1).leaf 1 z.2.2).counts.queries : ℕ) : ℝ≥0∞))).toReal
        = 9/14 := by
  let F := samplers.withOffset 0
  change (CostedLaw.expectation (F.stopped weights 4 positive_weights capacity_weights)
    (fun z => (((F.program z.1).leaf F.oracle z.2.2).counts.queries : ℝ≥0∞))).toReal = _
  rw [F.stopped_cost weights 4 positive_weights capacity_weights HybridCounts.queries]
  rw [ENNReal.toReal_sum (fun u _ => ENNReal.mul_ne_top
    (ENNReal.div_ne_top (by simp) (by exact_mod_cast positive_weights.ne'))
    (F.leaf_cost_finite u HybridCounts.queries).ne)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast]
  simp_rw [F.leaf_cost_pure (Ket (0 : Fin 2)) rfl _ HybridCounts.queries]
  norm_num [F, Family.withOffset, samplers, roundProgram, weights, weightTotal,
    Fin.sum_univ_succ, HybridProgram.evalCounts, HybridCounts.zero,
    HybridCounts.plus, branchMass, MeasureProb, Collapse, Qatlib.Foundations.PureStateMath.Ket,
    BornProb, ApplyGate, Projector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Qatlib.Stage.MatrixOptimization.Regression
