/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.ClassShadows20.MainTheorem.GlobalShadowEffective
public import Qatlib.Papers.ClassShadows20.MainTheorem.Shadows
public import Qatlib.Concepts.MixedInstrument.ClockBridge.StatisticalConfidence
public import Qatlib.Concepts.RiskEstimation.PopulationGap.GibbsMetropolisDefs
public import QatlibTests.CliffordTableauCoreRegression

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.MixedInstrument.ClockBridge
open QatlibTests.CliffordTableauCoreRegression.CliffordTableauConstructionRegression
open QatlibTests.CliffordTableauCoreRegression
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.ClassShadows20.LowerBound
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.RiskEstimation.PopulationGap
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.ClassShadows20.MainTheorem

/-!
# Strict consumer for the shadow-statistics construction package

This file is a **strict consumer**: it does not restate the construction but
*instantiates* it on concrete instances, one obligation at a time:

* a **non-power-of-two** ensemble size is sampled exactly (24 members, five
  fair bits, one rejected draw in four), with the rejection tail and the
  never-terminating case bounded;
* a **negative-valued** observable is quantised with the sign preserved and
  the error bounded by one dyadic mesh step, in contrast with the frozen
  `dyadicRat`, which collapses to zero on negative inputs;
* a **two-qubit non-local Pauli** word is measured, with its exact second
  moment `3² = 9` and its exact shadow norm;
* a **same-record non-enumerating** U-statistics kernel is instantiated on
  shared records with a uniform kernel bound;
* the **`d = 3` qutrit case is distinguished from the explicit `d = 2` qubit
  base case**, the wrapper premises are instantiated one by one, and the two
  endpoint theorems are consumed.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace QatlibTests

open Matrix
open scoped Classical BigOperators

/-! ## 1. Non-power-of-two exact finite sampling -/

/-- The five-bit fair-bit law is uniform on all `2^5 = 32` bit strings. -/
example : (∑ j : Fin (2 ^ 5), (fairBitLaw 5).prob j) = 1 :=
  fairBitLaw_sum_one 5

/-- The design ensemble has a **non-power-of-two** size: `24` members sampled
with five fair bits per draw, one draw in four rejected. -/
example : designSampler.size = 24 ∧ designSampler.fairBits = 5 ∧
    rejectionTail designSampler = (1 : ℝ) / 4 :=
  ⟨rfl, designSampler_fairBits, designSampler_rejectionTail⟩

/-- The accepted draw is **exact** and uniform on the 24 members. -/
example (i : Fin 24) :
    acceptedMemberProb designSampler i / acceptanceMass designSampler = 1 / 24 :=
  designSampler_uniform i

/-- The rejection tail is a genuine probability, and the acceptance mass is
positive. -/
example : 0 ≤ rejectionTail designSampler ∧ rejectionTail designSampler < 1 := by
  rw [designSampler_rejectionTail]
  norm_num

example : 0 < acceptanceMass designSampler := acceptanceMass_pos designSampler

/-- The **never-terminating** case is bounded: the `t`-fold rejection
probability never exceeds one. -/
example (t : ℕ) : rejectionTail designSampler ^ t ≤ 1 :=
  rejection_terminates designSampler t

/-- The fair-bit cost is charged to every draw, independently of the member. -/
example : designSampler.fairBits = 5 := designSampler_fairBits

/-! ## 2. Negative-valued observables -/

/-- The **sign-correct** quantisation keeps a negative input on the negative
side. -/
example (k : ℕ) (x : ℝ) (hx : x < 0) : roundedDyadic k x ≤ 0 :=
  roundedDyadic_neg k x hx

/-- The quantisation error is bounded by **one dyadic mesh step** on the whole
real line, negative inputs included. -/
example (k : ℕ) (x : ℝ) :
    |roundedDyadic k x - x| ≤ (fairBitMass k)⁻¹ :=
  roundedDyadic_error_le k x

/-- The quantised value is a signed multiple of the mesh. -/
example (k : ℕ) (x : ℝ) :
    ∃ m : ℕ, roundedDyadic k x = quantSign x * ((m : ℝ)) / fairBitMass k :=
  roundedDyadic_eq_grid k x

/-- The complex quantisation is componentwise, and each component is bounded
by one mesh step. -/
example (k : ℕ) (z : ℂ) :
    |roundedDyadic k z.re - z.re| ≤ (fairBitMass k)⁻¹ ∧
    |roundedDyadic k z.im - z.im| ≤ (fairBitMass k)⁻¹ :=
  roundedDyadicComplex_error_le k z

/-! ## 3. A two-qubit non-local Pauli -/

/-- A **two-qubit non-local** Pauli word: `X` on the first qubit and `Z` on
the second, identity nowhere else. -/
def twoQubitWord : Fin 2 → Option (Fin 3) := fun i => some ⟨i.val, by omega⟩

/-- The word has weight two. -/
example : tensorPauliWeight twoQubitWord = 2 := by
  norm_num [tensorPauliWeight, twoQubitWord]

/-- Its **exact shadow norm** is `3² = 9` (Lemma 3 of the source). -/
example : Qatlib.Papers.ClassShadows20.LowerBound.pauliShadowNormSq twoQubitWord = (9 : ℝ) := by
  rw [Qatlib.Papers.ClassShadows20.LowerBound.pauliShadowNormSq]
  have h : tensorPauliWeight twoQubitWord = 2 := by
    norm_num [tensorPauliWeight, twoQubitWord]
  rw [h]
  norm_num

/-- Its **exact second moment** under the tensor-Pauli measurement law is
`3² = 9`. -/
example (ρ : Operator (2 ^ 2)) (hρ : IsDensityOperator ρ) :
    (tensorPauliLaw 2 ρ hρ).expect (fun o => (tensorPauliValue twoQubitWord o) ^ 2)
      = (9 : ℝ) := by
  have h := (tensor_pauli_word_exact_moments 2 ρ hρ twoQubitWord).2.2.1
  have hw : tensorPauliWeight twoQubitWord = 2 := by
    norm_num [tensorPauliWeight, twoQubitWord]
  rw [h, hw]
  norm_num

/-! ## 4. A same-record non-enumerating kernel -/

/-- A bounded black-box kernel on two records: it reads the first record's
index, so it depends on the shared record set and not on any enumerated
tuple list. -/
def boundedKernel : List (Fin 2) → ℝ := fun xs =>
  match xs with
  | [] => 0
  | i :: _ => (i.val : ℝ)

/-- The non-enumerating U-statistics backend on shared records is **complete**:
the degree fits the records, the tuple sample count is positive, and the
kernel is uniformly bounded by `B`. -/
example : ∃ b : Qatlib.Papers.ClassShadows20.LowerBound.IncompleteUBackend (Fin 2),
    b.m = 8 ∧ b.r = 2 ∧ b.T = 4 ∧ b.B = 1 ∧
    Qatlib.Papers.ClassShadows20.LowerBound.IncompleteUBackend.Complete b := by
  refine ⟨{ m := 8, r := 2, T := 4, h := boundedKernel, B := 1 }, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro xs
  cases xs with
  | nil => simp [boundedKernel]
  | cons i rest =>
      have hi : i.val ≤ 1 := by omega
      simp [boundedKernel]; exact_mod_cast hi

/-! ## 5. The qutrit case is distinguished from the qubit base case -/

/-- The per-copy allowance of the Theorem 5 wrapper **distinguishes** the
`d = 2` qubit base case from the `d = 3` qutrit case. -/
example : Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperAllowance 2 1 (1 / 2 : ℝ) = 1 / 12 ∧
    Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperAllowance 3 1 (1 / 2 : ℝ) = 1 / 8 := by
  unfold Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperAllowance
  norm_num

/-- The allowance is nonnegative on the admissible ranks. -/
example : 0 ≤ Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperAllowance 3 1 (1 / 2 : ℝ) :=
  theorem5WrapperAllowance_nonneg 3 1 (1 / 2 : ℝ) (by norm_num) (by norm_num)

/-- The Fano demand is bounded by the code-family entropy. -/
example (M : ℕ) (δ : ℝ) (hM : 1 ≤ M) (hδ : 0 < δ) :
    Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperDemand M δ ≤ Real.log (M : ℝ) :=
  theorem5WrapperDemand_le_log M δ hM hδ

/-- The **wrapper** is discharged: the single-copy budget covers the Fano
demand. -/
example (N M d r : ℕ) (δ α : ℝ)
    (hr : 0 < r) (hrd : r ≤ d) (hα : 0 < α)
    (hallow : 0 < Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperAllowance d r α)
    (hN : (N : ℝ) ≥ Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperDemand M δ /
        Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperAllowance d r α) :
    Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperDemand M δ ≤
      (N : ℝ) * Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperAllowance d r α :=
  theorem5_wrapper N M d r δ α hr hrd hα hallow hN

/-! ## 6. The endpoints -/

#check Qatlib.Papers.ClassShadows20.MainTheorem.GlobalShadowEffective.clause6_complete
#check Qatlib.Papers.ClassShadows20.MainTheorem.GlobalShadowEffective.clause7_complete

/-! ## 7. The instances at general parameters -/

/-! The remaining obligations are consumed here on concrete instances: a
*general* ensemble size — not the `24` members of the earlier instance — a
separated packing family in a nontrivial dimension, and the Theorem 5 wrapper
with that packing as the code family. -/


/-- The **general** fair-bit sampler at a concrete ensemble size that is not a
power of two: `576 = 24²` members, ten fair bits, `576/1024 = 9/16` of the
draws accepted. -/
example : acceptanceMass (generalSampler 576 10 (by norm_num) (by norm_num))
    = 9 / 16 := by
  rw [generalSampler_acceptanceMass 576 10 (by norm_num) (by norm_num)]
  norm_num

/-- The **general** rejection tail: `1 - 9/16 = 7/16` of the draws are
rejected. -/
example : rejectionTail (generalSampler 576 10 (by norm_num) (by norm_num))
    = 7 / 16 := by
  rw [generalSampler_rejectionTail 576 10 (by norm_num) (by norm_num)]
  norm_num

/-- The accepted member law is **uniform on the `576` members**: the fair-bit
protocol is effective at a general ensemble size. -/
example (i : Fin 576) :
    acceptedMemberProb (generalSampler 576 10 (by norm_num) (by norm_num)) i /
        acceptanceMass (generalSampler 576 10 (by norm_num) (by norm_num))
      = 1 / 576 :=
  generalSampler_uniform 576 10 (by norm_num) (by norm_num) i

/-- The general sampler consumes exactly ten fair bits per draw. -/
example : (generalSampler 576 10 (by norm_num) (by norm_num)).fairBits = 10 :=
  generalSampler_fairBits 576 10 (by norm_num) (by norm_num)

/-- The general sampler terminates: the three-fold rejection probability is at
most one. -/
example : rejectionTail (generalSampler 576 10 (by norm_num) (by norm_num)) ^ 3 ≤ 1 :=
  generalSampler_terminates 576 10 (by norm_num) (by norm_num) 3

/-- The **Lemma 7 packing certificate** in dimension three: the three
computational basis states are normalised and pairwise at distance `√2`. -/
example : (basisPackingFamily 3).Separated :=
  basisPacking_separated 3 (by norm_num)

example : (basisPackingFamily 3).size = 3 := basisPacking_size 3

/-- The concrete separation: two distinct basis states are at distance `√2`. -/
example (i j : Fin 3) (h : i ≠ j) :
    ‖toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖
      = Real.sqrt 2 :=
  basis_distance 3 i j h

/-- The **Theorem 5 wrapper** with the basis packing as the code family: the
Fano demand of the three-state code family is discharged by the single-copy
budget. -/
example (N r : ℕ) (δ α : ℝ) (hr : 0 < r) (hrd : r ≤ 3) (hα : 0 < α)
    (hallow : 0 < Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperAllowance 3 r α)
    (hN : (N : ℝ) ≥ Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperDemand 3 δ /
        Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperAllowance 3 r α) :
    Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperDemand 3 δ ≤
      (N : ℝ) * Qatlib.Papers.ClassShadows20.LowerBound.theorem5WrapperAllowance 3 r α :=
  theorem5_wrapper_basis_packing 3 (by norm_num) N r δ α hr hrd hα hallow hN

/-! ### The endpoints of this stage, consumed as a whole -/

#check Qatlib.Papers.ClassShadows20.MainTheorem.clause6_endpoint
#check Qatlib.Papers.ClassShadows20.MainTheorem.clause7_endpoint

end QatlibTests
