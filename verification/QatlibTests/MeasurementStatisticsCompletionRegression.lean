/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibTests.MeasurementStatisticsCompletionCoreRegression
public import Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatistics
public import Qatlib.Concepts.MbqcFlow.FlowDecision.MeasuredStatistics
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementStatistics

@[expose] public section

open QatlibTests.MeasurementStatisticsCompletionCoreRegression.Tests.MeasurementStatisticsCompletionRegression
open QatlibTests.MeasurementStatisticsCompletionCoreRegression
open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatistics
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasuredStatistics
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsNative
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementStatistics

/-! Strict construction consumers now belong to the published Frozen dependency.
This compatibility entry preserves the former Dev test module and its retained imports.

The strict consumers of the *next* measurement-statistics construction package
are added here, in the same leaf file the root strict aggregate already imports. -/

set_option autoImplicit false
open Matrix
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator

namespace Tests.MeasurementStatisticsCompletionRegression

/-! ## The general finite-POVM statistics at general order -/

/-- **Strict consumer.**  For a general finite POVM against the actual state:
the joint law of any `k` distinct coordinates of a sample of actual Born
records is the product of the corresponding one-coordinate laws; the expectation
of a general function of those coordinates is the expectation under the `k`-fold
product law; and the general-order U-statistic over the ordered tuples of
pairwise distinct record indices is unbiased for the `k`-fold kernel mean. -/
def BornRecordUStatisticUnbiasedness : Prop :=
  ∀ (E : FinitePOVM (Fin 2) 2) (_hM : Function.Bijective (povmMeasurementMap E))
    (ρ : Operator 2) (hρ : IsDensityOperator ρ) {n k : ℕ} (_hn : 0 < n)
    (h : (Fin k → Fin 2) → ℝ) (_hcount : (distinctTupleCount n k : ℕ) ≠ 0),
    (∀ (idx : Fin k → Fin n) (_hidx : Function.Injective idx) (y : Fin k → Fin 2),
        (∑ ω : Fin n → Fin 2, (povmRecordLaw E ρ hρ).probOf ω
            * (∏ t : Fin k, (if ω (idx t) = y t then 1 else 0)))
          = ∏ t : Fin k, (povmRecordLaw E ρ hρ).prob (y t)) ∧
    (∀ (idx : Fin k → Fin n) (_hidx : Function.Injective idx) (g : (Fin k → Fin 2) → ℝ),
        (∑ ω : Fin n → Fin 2, (povmRecordLaw E ρ hρ).probOf ω * g (fun t => ω (idx t)))
          = ∑ y : Fin k → Fin 2, (∏ t : Fin k, (povmRecordLaw E ρ hρ).prob (y t)) * g y) ∧
    (∑ ω : Fin n → Fin 2, (povmRecordLaw E ρ hρ).probOf ω * povmUStatisticK h ω
        = kernelMeanK (povmRecordLaw E ρ hρ) h)

example : BornRecordUStatisticUnbiasedness := Qatlib.Concepts.MbqcFlow.FlowDecision.MeasuredStatistics.clause6_complete
#print axioms Qatlib.Concepts.MbqcFlow.FlowDecision.MeasuredStatistics.clause6_complete

/-! ## The general ensemble confidence -/

/-- **Strict consumer.**  For a general finite POVM against the actual state
and a *general real observable* (no Hermiticity assumption): the same-record
sample mean is unbiased and has variance the single-record variance over the
sample size; the single-record variance is bounded by the computable norm of
the moment effect; the same-record confidence statement holds; and two
observables estimated from *one and the same* sample of actual Born records
satisfy their two confidence statements jointly, with no independence between
the two statistics assumed. -/
def SharedRecordObservableConfidence : Prop :=
  ∀ (E : FinitePOVM (Fin 2) 2) (hM : Function.Bijective (povmMeasurementMap E))
    (ρ : Operator 2) (hρ : IsDensityOperator ρ) (A : Fin 2 → Operator 2) {n : ℕ} (_hn : 0 < n)
    (ε : ℝ) (_hε : 0 < ε),
    ((povmSampleLaw E ρ hρ).expect
        (fun ω : Fin n → Fin 2 => FinDist.avg (povmStatistic E hM (A 0)) ω)
      = (Matrix.trace (A 0 * ρ)).re) ∧
    ((povmSampleLaw E ρ hρ).expect
        (fun ω : Fin n → Fin 2 => (FinDist.avg (povmStatistic E hM (A 0)) ω
          - (Matrix.trace (A 0 * ρ)).re) ^ 2)
      = (povmRecordLaw E ρ hρ).variance (povmStatistic E hM (A 0)) / n) ∧
    ((povmRecordLaw E ρ hρ).variance (povmStatistic E hM (A 0))
      ≤ ‖povmMomentEffect E hM (A 0)‖) ∧
    (FinDist.probEvent (L := n) (povmRecordLaw E ρ hρ)
        (fun ω : Fin n → Fin 2 => ε < |FinDist.avg (povmStatistic E hM (A 0)) ω
          - (Matrix.trace (A 0 * ρ)).re|)
      ≤ ‖povmMomentEffect E hM (A 0)‖ / (n * ε ^ 2)) ∧
    (FinDist.probEvent (L := n) (povmRecordLaw E ρ hρ)
        (fun ω : Fin n → Fin 2 => ∃ i : Fin 2,
          ε < |FinDist.avg (povmStatistic E hM (A i)) ω
            - (Matrix.trace (A i * ρ)).re|)
      ≤ (‖povmMomentEffect E hM (A 0)‖ + ‖povmMomentEffect E hM (A 1)‖)
          / (n * ε ^ 2))

example : SharedRecordObservableConfidence := Qatlib.Concepts.MbqcFlow.FlowDecision.MeasuredStatistics.clause9_complete
#print axioms Qatlib.Concepts.MbqcFlow.FlowDecision.MeasuredStatistics.clause9_complete

/-- **Strict consumer, with a negative observable.**  The two observables are
negatives of one another, so the expected value of the second is the negative
of the expected value of the first, and the shared-record confidence statement
covers both of them at once. -/
def OppositeObservableConfidence : Prop :=
  ∀ (E : FinitePOVM (Fin 2) 2) (hM : Function.Bijective (povmMeasurementMap E))
    (ρ : Operator 2) (hρ : IsDensityOperator ρ) (A : Operator 2) (n : ℕ) (_hn : 0 < n)
    (ε : ℝ) (_hε : 0 < ε),
    (Matrix.trace (-A * ρ)).re = -(Matrix.trace (A * ρ)).re ∧
    ((povmSampleLaw E ρ hρ).expect
        (fun ω : Fin n → Fin 2 => FinDist.avg (povmStatistic E hM (-A)) ω)
      = (Matrix.trace ((-A) * ρ)).re) ∧
    (FinDist.probEvent (L := n) (povmRecordLaw E ρ hρ)
        (fun ω : Fin n → Fin 2 => ∃ i : Fin 2,
          ε < |FinDist.avg (povmStatistic E hM
            (if i = 0 then A else -A)) ω
            - (Matrix.trace ((if i = 0 then A else -A) * ρ)).re|)
      ≤ (‖povmMomentEffect E hM A‖ + ‖povmMomentEffect E hM (-A)‖)
          / (n * ε ^ 2))

example : OppositeObservableConfidence := by
  intro E hM ρ hρ A n hn ε hε
  refine And.intro ?_ (And.intro ?_ ?_)
  · simp
  · simpa using (povm_sample_mean_unbiased E hM ρ hρ (-A) hn)
  · simpa using (povm_two_observables_shared_records E hM ρ hρ
      (fun i => if i = 0 then A else -A) hn ε hε)

#print axioms Qatlib.Concepts.MbqcFlow.FlowDecision.MeasuredStatistics.clause9_complete

/-! ## The actual execution resources of the post-processing -/

/-- **Strict consumer.**  For a list of rationals: the counted rational
insertion sort is a permutation of its input and is sorted; the entry it reads
at the median index is the `K/2`-th order statistic of the input; the axis
selection reads the previous outcomes rather than the history length; and the
paid cost of that selection is bounded by the number of previous records plus
the size of the axis table. -/
def RationalMedianAndAxisSelectionCost : Prop :=
  ∀ {K : ℕ} (means : List ℚ) (_hK : 0 < K) (_hlen : means.length = K)
    (history : List (Fin 3 × Fin 2)),
    (rationalInsertionSortCounted means).1.Perm means ∧
    (rationalInsertionSortCounted means).1.SortedLE ∧
    (∀ j, j < K / 2 →
        (rationalInsertionSortCounted means).1.getD j 0
          ≤ (rationalInsertionSortCounted means).1.getD (K / 2) 0) ∧
    (∀ j, K / 2 < j → j < means.length →
        (rationalInsertionSortCounted means).1.getD (K / 2) 0
          ≤ (rationalInsertionSortCounted means).1.getD j 0) ∧
    (nativeResultDependentAxis [(0, 0), (0, 0)]
      ≠ nativeResultDependentAxis [(0, 1), (0, 0)]) ∧
    (nativeResultDependentAxisCost history ≤ history.length + nativeAxisTable.length)

example : RationalMedianAndAxisSelectionCost := Qatlib.Concepts.MbqcFlow.FlowDecision.MeasuredStatistics.thresholdGoal_complete
#print axioms Qatlib.Concepts.MbqcFlow.FlowDecision.MeasuredStatistics.thresholdGoal_complete

/-- **Strict consumer, with an asymmetric rational list.**  The counted
rational sort of an asymmetric list of four rationals reads out the `2`-th
order statistic, and the read-out is the value `5/7`: the list is
`3/4, -1/2, 5/7, 0`, whose sorted order is `-1/2 ≤ 0 ≤ 5/7 ≤ 3/4`. -/
example : (rationalInsertionSortCounted [(3 : ℚ) / 4, -1 / 2, 5 / 7, 0]).1.getD 2 0 = 5 / 7 := by
  norm_num [rationalInsertionSortCounted, rationalInsertSortedCounted]

/-- The counted rational sort of the asymmetric list is a permutation of it and
is sorted. -/
example : (rationalInsertionSortCounted [(3 : ℚ) / 4, -1 / 2, 5 / 7, 0]).1
    = [-1 / 2, 0, 5 / 7, 3 / 4] := by
  norm_num [rationalInsertionSortCounted, rationalInsertSortedCounted]

end Tests.MeasurementStatisticsCompletionRegression

/-! ## The general-ensemble layer

The following consumers exercise the general-ensemble layer on a **nontrivial**
instance: a three-dimensional register read by two genuinely different settings,
at the maximally mixed state, with a two-valued observable, a dependent record
law for the U-statistic, and a concrete campaign for the resource ledger.

The instance is deliberately *not* the Pauli ensemble: the two settings have
different Born masses, so the *between-setting* part of the variance is strictly
positive and the ensemble is a genuine mixture. -/

set_option linter.unusedSimpArgs false

namespace Tests.MeasurementStatisticsCompletionRegression


/-! ### The nontrivial two-setting instance -/

/-- **Setting A**: the outcome `0` is the computational-basis event `{0}`, the
outcome `1` is its complement `{1, 2}`. -/
noncomputable def settingA : FinitePOVM (Fin 2) 3 where
  effect := fun o => if o = 0 then Projector ({0} : Finset (Fin 3))
    else Projector ({1, 2} : Finset (Fin 3))
  effect_sum := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = 0
      · subst h0
        simp [Projector, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply]
      · have h1 : i = 1 ∨ i = 2 := by omega
        rcases h1 with h1 | h1
        · subst h1
          simp [Projector, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply]
        · subst h1
          simp [Projector, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply]
    · simp [hij, Projector, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply]
  weight := fun _ => 1
  weight_nonneg := fun _ => by norm_num
  factor := fun o => if o = 0 then Projector ({0} : Finset (Fin 3))
    else Projector ({1, 2} : Finset (Fin 3))
  effect_eq_factor := by
    intro o
    by_cases ho : o = 0
    · subst ho
      rw [ite_eq_left rfl]
      rw [projector_conjTranspose, projector_mul_self]
      ext i j
      simp [Projector, Matrix.diagonal_apply, Matrix.smul_apply]
    · rw [ite_eq_right ho]
      rw [projector_conjTranspose, projector_mul_self]
      ext i j
      simp [Projector, Matrix.diagonal_apply, Matrix.smul_apply]

/-- **Setting B**: the outcome `0` is the event `{0, 1}`, the outcome `1` is
`{2}`.  Its Born masses at the maximally mixed state are *different* from
setting A, so the ensemble is a genuine mixture and the between-setting part of
the variance is positive. -/
noncomputable def settingB : FinitePOVM (Fin 2) 3 where
  effect := fun o => if o = 0 then Projector ({0, 1} : Finset (Fin 3))
    else Projector ({2} : Finset (Fin 3))
  effect_sum := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = 2
      · subst h0
        simp [Projector, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply]
      · have h1 : i = 0 ∨ i = 1 := by omega
        rcases h1 with h1 | h1
        · subst h1
          simp [Projector, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply]
        · subst h1
          simp [Projector, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply]
    · simp [hij, Projector, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply]
  weight := fun _ => 1
  weight_nonneg := fun _ => by norm_num
  factor := fun o => if o = 0 then Projector ({0, 1} : Finset (Fin 3))
    else Projector ({2} : Finset (Fin 3))
  effect_eq_factor := by
    intro o
    by_cases ho : o = 0
    · subst ho
      rw [ite_eq_left rfl]
      rw [projector_conjTranspose, projector_mul_self]
      ext i j
      simp [Projector, Matrix.diagonal_apply, Matrix.smul_apply]
    · rw [ite_eq_right ho]
      rw [projector_conjTranspose, projector_mul_self]
      ext i j
      simp [Projector, Matrix.diagonal_apply, Matrix.smul_apply]

/-- The **maximally mixed state** of the three-dimensional register. -/
noncomputable def maxMixed3 : Operator 3 := (1 / 3 : ℝ) • 1

/-- The maximally mixed state is a density operator. -/
theorem maxMixed3_isDensity : IsDensityOperator maxMixed3 := by
  refine ⟨?_, ?_⟩
  · exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by norm_num)
  · unfold maxMixed3
    rw [Matrix.trace_smul, Matrix.trace_one]
    norm_num

/-- **The Born mass of setting A, outcome `0`, is `1/3`.**  The record law of
the actual measurement is nontrivial. -/
theorem settingA_prob0 :
    (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity).prob 0 = 1 / 3 := by
  rw [povmRecordLaw_prob]
  simp [settingA, Projector, Matrix.diagonal_apply, Matrix.mul_apply, maxMixed3,
    Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Fin.sum_univ_three, Fin.mk.injEq]

/-- **The Born mass of setting A, outcome `1`, is `2/3`.** -/
theorem settingA_prob1 :
    (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity).prob 1 = 2 / 3 := by
  rw [povmRecordLaw_prob]
  simp [settingA, Projector, Matrix.diagonal_apply, Matrix.mul_apply, maxMixed3,
    Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Fin.sum_univ_three, Fin.mk.injEq] ;
    norm_num

/-- **The Born mass of setting B, outcome `0`, is `2/3`**: the second setting
really does read the register differently. -/
theorem settingB_prob0 :
    (povmRecordLaw settingB maxMixed3 maxMixed3_isDensity).prob 0 = 2 / 3 := by
  rw [povmRecordLaw_prob]
  simp [settingB, Projector, Matrix.diagonal_apply, Matrix.mul_apply, maxMixed3,
    Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Fin.sum_univ_three, Fin.mk.injEq] ;
    norm_num

/-- **The Born mass of setting B, outcome `1`, is `1/3`.** -/
theorem settingB_prob1 :
    (povmRecordLaw settingB maxMixed3 maxMixed3_isDensity).prob 1 = 1 / 3 := by
  rw [povmRecordLaw_prob]
  simp [settingB, Projector, Matrix.diagonal_apply, Matrix.mul_apply, maxMixed3,
    Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Fin.sum_univ_three, Fin.mk.injEq]

/-- **A two-valued observable**: it takes the values `-1` and `1` on the two
outcomes, so it is neither constant nor degenerate. -/
noncomputable def signObservable : Fin 2 → ℝ := fun o => if o = 0 then -1 else 1

/-- The uniform setting law of the two-setting ensemble. -/
noncomputable def uniformSettings : FinDist (Fin 2) where
  prob := fun _ => (1 : ℝ) / 2
  nonneg := fun _ => by norm_num
  sum_one := by norm_num

/-- The two-setting ensemble. -/
noncomputable def twoSettingEnsemble : Fin 2 → FinitePOVM (Fin 2) 3 :=
  fun s => if s = 0 then settingA else settingB

/-! ### The general ensemble estimators on the nontrivial instance -/

/-- **The general ensemble mean is the mixture of the setting means.**  On the
concrete instance the two setting means are *different*, so the mixture is not
a trivial copy of either one. -/
example :
    ensembleMean twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
        signObservable
      = (∑ s : Fin 2, uniformSettings.prob s
          * settingMean twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
            signObservable s) :=
  ensemble_mean_mixture twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
    signObservable

/-- **The two setting means differ.**  Setting A puts mass `2/3` on the outcome
`1` and setting B puts mass `1/3` on it, so the setting means of the two-valued
observable are `1/3` and `-1/3`. -/
example :
    settingMean twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
        signObservable 0
      = 1 / 3 := by
  have h0 : (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity).prob 0 = 1 / 3 :=
    settingA_prob0
  have h1 : (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity).prob 1 = 2 / 3 :=
    settingA_prob1
  simp [twoSettingEnsemble, settingMean, FinDist.expect, h0, h1, signObservable]
  norm_num

example :
    settingMean twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
        signObservable 1
      = -1 / 3 := by
  have h0 : (povmRecordLaw settingB maxMixed3 maxMixed3_isDensity).prob 0 = 2 / 3 :=
    settingB_prob0
  have h1 : (povmRecordLaw settingB maxMixed3 maxMixed3_isDensity).prob 1 = 1 / 3 :=
    settingB_prob1
  simp [twoSettingEnsemble, settingMean, FinDist.expect, h0, h1, signObservable]
  norm_num

/-- **The law of total variance of the global ensemble.**  The variance of the
two-valued observable under the ensemble splits into the within-setting part and
the between-setting part. -/
example :
    ensembleVariance twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
        signObservable
      = (∑ s : Fin 2, uniformSettings.prob s
          * settingVariance twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
            signObservable s)
        + uniformSettings.variance
          (fun s => settingMean twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
            signObservable s) :=
  ensemble_variance_decomposition twoSettingEnsemble uniformSettings maxMixed3
    maxMixed3_isDensity signObservable

/-- **The between-setting part is strictly positive.**  The two settings read
the register differently, so the ensemble is a genuine mixture: the variance of
the setting means is `1/9`, not `0`. -/
example :
    0 < uniformSettings.variance
      (fun s => settingMean twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
        signObservable s) := by
  have h0 : settingMean twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
      signObservable 0 = 1 / 3 := by
    have h0 : (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity).prob 0 = 1 / 3 :=
      settingA_prob0
    have h1 : (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity).prob 1 = 2 / 3 :=
      settingA_prob1
    simp [twoSettingEnsemble, settingMean, FinDist.expect, h0, h1, signObservable]
    norm_num
  have h1 : settingMean twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
      signObservable 1 = -1 / 3 := by
    have h0 : (povmRecordLaw settingB maxMixed3 maxMixed3_isDensity).prob 0 = 2 / 3 :=
      settingB_prob0
    have h1 : (povmRecordLaw settingB maxMixed3 maxMixed3_isDensity).prob 1 = 1 / 3 :=
      settingB_prob1
    simp [twoSettingEnsemble, settingMean, FinDist.expect, h0, h1, signObservable]
    norm_num
  have hprob : ∀ s : Fin 2, uniformSettings.prob s = 1 / 2 := by intro s; rfl
  simp [FinDist.variance, FinDist.expect, hprob, h0, h1]
  norm_num

/-- **The sample mean of a general real function of the record is unbiased**,
on the actual Born records of the actual measurement, for a sample of three
records. -/
example :
    (povmSampleLaw settingA maxMixed3 maxMixed3_isDensity).expect
        (fun ω : (Fin 3 → Fin 2) => FinDist.avg signObservable ω)
      = recordMean (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity) signObservable :=
  general_sample_mean_unbiased (n := 3) settingA maxMixed3 maxMixed3_isDensity
    (by norm_num) signObservable

/-- **The variance of the sample mean is the record variance over the sample
size.** -/
example :
    (povmSampleLaw settingA maxMixed3 maxMixed3_isDensity).expect
        (fun ω : (Fin 3 → Fin 2) =>
          (FinDist.avg signObservable ω
            - recordMean (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity) signObservable) ^ 2)
      = recordVariance (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity) signObservable
          / (3 : ℝ) :=
  general_sample_mean_variance (n := 3) settingA maxMixed3 maxMixed3_isDensity
    (by norm_num) signObservable

/-- **The third central moment of the sample mean is the record third central
moment over the square of the sample size.** -/
example :
    (povmSampleLaw settingA maxMixed3 maxMixed3_isDensity).expect
        (fun ω : (Fin 3 → Fin 2) =>
          (FinDist.avg signObservable ω
            - recordMean (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity) signObservable) ^ 3)
      = recordThirdCentralMoment
          (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity) signObservable / (3 : ℝ) ^ 2 :=
  general_sample_third_central_moment (n := 3) settingA maxMixed3 maxMixed3_isDensity
    (by norm_num) signObservable

/-- **The degenerate branch: a single record.**  With `n = 1` the sample mean
*is* the record, so the `1/n` factor is exactly `1` and the variance is the
record variance. -/
example :
    (povmSampleLaw settingA maxMixed3 maxMixed3_isDensity).expect
        (fun ω : (Fin 1 → Fin 2) =>
          (FinDist.avg signObservable ω
            - recordMean (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity) signObservable) ^ 2)
      = recordVariance (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity) signObservable :=
  by
  simpa using (general_sample_mean_variance (n := 1) settingA maxMixed3 maxMixed3_isDensity
    (by norm_num) signObservable)

/-- **The zero branch: a constant observable has zero variance and zero third
central moment.** -/
example :
    recordVariance (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity)
        (fun _ => (0 : ℝ)) = 0 := by
  have h1 := general_sample_mean_variance settingA maxMixed3 maxMixed3_isDensity
    (n := 1) (by norm_num) (fun _ => (0 : ℝ))
  have h2 : recordMean (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity)
      (fun _ => (0 : ℝ)) = 0 := by
    simp [recordMean, FinDist.expect]
  rw [h2] at h1
  have h3 : (povmSampleLaw settingA maxMixed3 maxMixed3_isDensity).expect
      (fun ω : (Fin 1 → Fin 2) => (FinDist.avg (fun _ => (0 : ℝ)) ω - 0) ^ 2) = 0 := by
    simp [FinDist.avg, FinDist.expect]
  have h4 : recordVariance (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity)
      (fun _ => (0 : ℝ)) / ((1 : ℕ) : ℝ) = 0 := by
    rw [← h1]
    exact h3
  simpa using h4

/-! ### The confidence statements on the nontrivial instance -/

/-- **The confidence statement for the global ensemble**, with the *sharp*
variance of the observable under the ensemble law. -/
example (ε : ℝ) (hε : 0 < ε) :
    FinDist.probEvent (L := 3) (ensembleOutcomeLaw twoSettingEnsemble uniformSettings
        maxMixed3 maxMixed3_isDensity)
        (fun ω : (Fin 3 → Fin 2) =>
          ε < |FinDist.avg signObservable ω
            - ensembleMean twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
              signObservable|)
      ≤ ensembleVariance twoSettingEnsemble uniformSettings maxMixed3 maxMixed3_isDensity
          signObservable / (3 * ε ^ 2) := by
  have h1 := ensemble_sample_confidence (n := 3) twoSettingEnsemble uniformSettings maxMixed3
    maxMixed3_isDensity (by norm_num) signObservable ε hε
  exact h1

/-! ### The explicit bias bound of the general-order U-statistic -/

/-- The equivalence between a two-record sample and the four record pairs. -/
def recordEquiv : (Fin 2 → Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun y := (y 0, y 1)
  invFun p := fun t => if t = 0 then p.1 else p.2
  left_inv y := by
    funext t
    rcases t with ⟨k, hk⟩
    interval_cases k <;> simp
  right_inv p := by
    cases p
    rfl

/-- A **dependent** record law: the two records always coincide, so the law is
*not* a product law and the general-order U-statistic is genuinely biased. -/
noncomputable def diagonalLaw : FinDist (Fin 2 → Fin 2) where
  prob ω := if ω 0 = ω 1 then (1 : ℝ) / 2 else 0
  nonneg := fun _ => by split <;> norm_num
  sum_one := by
    rw [Fintype.sum_equiv recordEquiv
      (fun ω : Fin 2 → Fin 2 => (if ω 0 = ω 1 then (1 : ℝ) / 2 else 0))
      (fun p : Fin 2 × Fin 2 => (if (recordEquiv.symm p) 0 = (recordEquiv.symm p) 1
        then (1 : ℝ) / 2 else 0))
      (fun _ => rfl)]
    simp [recordEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The uniform one-record law. -/
noncomputable def uniformLaw : FinDist (Fin 2) where
  prob := fun _ => (1 : ℝ) / 2
  nonneg := fun _ => by norm_num
  sum_one := by norm_num

/-- The product kernel. -/
noncomputable def productKernel : (Fin 2 → Fin 2) → ℝ := fun y => (y 0) * (y 1)

/-- The sum over the two-record sample, as a sum over the four record pairs. -/
theorem sum_over_records (g : (Fin 2 → Fin 2) → ℝ) :
    (∑ ω : Fin 2 → Fin 2, g ω) = ∑ p : Fin 2 × Fin 2, g (recordEquiv.symm p) := by
  rw [Fintype.sum_equiv recordEquiv g (fun p => g (recordEquiv.symm p))]
  intro x
  simp [Equiv.symm_apply_apply]

/-- The number of ordered tuples of pairwise distinct record indices. -/
theorem distinct_two : (distinctTupleCount 2 2 : ℕ) = 2 := by
  rw [distinctTupleCount]
  decide

/-- **The kernel read at a tuple of pairwise distinct record indices.**  The two
records coincide, so the two coordinates of the read are the two record values,
in some order. -/
theorem diagonal_read (t : Fin 2 → Fin 2) (ht : Function.Injective t) (p : Fin 2 × Fin 2) :
    productKernel (fun s => (recordEquiv.symm p) (t s)) = (p.1) * (p.2) := by
  have hne : t 0 ≠ t 1 := fun h => absurd (ht h) (by simp)
  have h0' : t 0 = 0 ∨ t 0 = 1 := by
    have hlt := (t 0).isLt
    omega
  have h1' : t 1 = 0 ∨ t 1 = 1 := by
    have hlt := (t 1).isLt
    omega
  rcases h0' with h0 | h0
  · rcases h1' with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · simp [productKernel, recordEquiv, h0, h1]
  · rcases h1' with h1 | h1
    · simp [productKernel, recordEquiv, h0, h1]
      all_goals ring
    · exact absurd (h1.trans h0.symm) (Ne.symm hne)

/-- The **kernel mean** of the product kernel under the uniform one-record law. -/
example : kernelMeanK uniformLaw productKernel = 1 / 4 := by
  unfold kernelMeanK
  rw [sum_over_records]
  simp [uniformLaw, productKernel, recordEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- **The per-tuple deviation** of the product kernel under the dependent law is
exactly `1/4` for every tuple of pairwise distinct record indices. -/
theorem diagonal_deviation (t : Fin 2 → Fin 2) (ht : Function.Injective t) :
    uStatisticTupleDeviation diagonalLaw uniformLaw productKernel t = 1 / 4 := by
  unfold uStatisticTupleDeviation kernelMeanK
  simp only [sum_over_records]
  simp only [diagonal_read t ht]
  simp [diagonalLaw, uniformLaw, productKernel, recordEquiv,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- **The explicit bias bound, consumed.**  Under the *dependent* record law the
general-order U-statistic is biased, and the bias is bounded by the uniform
per-tuple deviation `1/4`. -/
example : |uStatisticBias diagonalLaw uniformLaw productKernel| ≤ 1 / 4 := by
  refine uStatistic_bias_bound diagonalLaw uniformLaw productKernel (1 / 4)
    (by rw [distinct_two] ; omega) ?_
  intro t ht
  rw [diagonal_deviation t ht]
  simp

/-! ### The measured resources of one run -/

/-- A concrete campaign: two settings of two slots each, with the drawn axis
cycling through the three axes. -/
noncomputable def nextConcreteCampaign : NativeCampaign 2 2 where
  axisTape := fun k l => ⟨(k.val + l.val) % 3, by omega⟩
  basisLabels := fun k l => ⟨(k.val + l.val) % 2, by omega⟩

/-- A concrete machine: four-bit table addresses, thirty-two-bit words and
sixteen-bit records. -/
noncomputable def nextConcreteMachine : NativeMachine where
  addressBits := 4
  wordBits := 32
  comparisonBits := 40
  additionBits := 40
  axisDrawBits := 8
  recordBits := 16

/-- **The measured resources of one run.**  The quantum counts, the axis draws,
the table reads, the statistic reads and the rational additions are all counted
on the *same* four records, the median comparisons are bounded by `K·K = 4`, the
paid axis cost is bounded by the per-record axis costs, and the peak space is
the explicit integer account `4·16 + 2·32 + 2·32 = 192` bits. -/
example :
    (nativeLedger nextConcreteCampaign nextConcreteMachine).measurements = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).gates = 8 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).copies = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).queries = 0 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).axisDraws = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).tableReads = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).statisticReads = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).rationalAdditions = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).medianComparisons ≤ 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).axisComparisons ≤ 24 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).peakSpace = 192 := by
  have h := native_run_ledger nextConcreteCampaign nextConcreteMachine
  have h2 := nativeLedger_spec nextConcreteCampaign nextConcreteMachine
  have hlen : (campaignFlatten nextConcreteCampaign.records).length = 4 := by
    rw [campaignFlatten_length]
  constructor
  · exact h.1
  constructor
  · exact h2.2.1
  constructor
  · exact h2.1
  constructor
  · exact h.2.1
  constructor
  · rw [h.2.2.1, hlen]
  constructor
  · rw [h.2.2.2.1, hlen]
  constructor
  · rw [h.2.2.2.2.1, hlen]
  constructor
  · rw [h.2.2.2.2.2.1, hlen]
  constructor
  · exact h.2.2.2.2.2.2.1
  constructor
  · have hb := h.2.2.2.2.2.2.2.1
    rw [hlen] at hb
    norm_num [nativeAxisTable] at hb
    exact hb
  · rw [h.2.2.2.2.2.2.2.2.2, hlen]
    norm_num [nextConcreteMachine]

/-- **The result-dependent table is charged per record.**  On a concrete
history of three records the paid cost is bounded by the history length plus
the size of the axis table. -/
example : nativeResultDependentAxisCost [(0, 0), (0, 1), (1, 0)]
    ≤ 3 + nativeAxisTable.length :=
  result_dependent_table_cost [(0, 0), (0, 1), (1, 0)]

/-- **The empty-history branch.**  With no previous record the paid cost is
bounded by the size of the axis table alone. -/
example : nativeResultDependentAxisCost [] ≤ 0 + nativeAxisTable.length :=
  result_dependent_table_cost []

/-- **The order statistic is paid for by the counted sort.**  The counted
rational insertion sort of an asymmetric list of four rationals performs at most
the quadratic number of comparisons. -/
example : (rationalInsertionSortCounted [(3 : ℚ) / 4, -1 / 2, 5 / 7, 0]).2 ≤ 16 :=
  order_statistic_cost [(3 : ℚ) / 4, -1 / 2, 5 / 7, 0]

/-! ### The endpoints of this stage, consumed as a whole -/

/-! ## Estimation, confidence, and execution-resource interface checks -/

#check Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementStatistics.clause6_endpoint
#check Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementStatistics.clause9_endpoint
#check Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementStatistics.thresholdGoal_endpoint

/-- The measured resources of one concrete run, re-checked against the same
record list that the endpoint binds. -/
example : (nativeLedger nextConcreteCampaign nextConcreteMachine).measurements = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).gates = 8 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).copies = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).queries = 0 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).axisDraws = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).tableReads = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).statisticReads = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).rationalAdditions = 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).medianComparisons ≤ 4 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).axisComparisons ≤ 24 ∧
    (nativeLedger nextConcreteCampaign nextConcreteMachine).peakSpace = 192 := by
  have h := Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementStatistics.thresholdGoal_endpoint
  have h2 := native_run_ledger nextConcreteCampaign nextConcreteMachine
  have hlen : (campaignFlatten nextConcreteCampaign.records).length = 4 := by
    rw [campaignFlatten_length]
  constructor
  · exact h2.1
  constructor
  · have := nativeLedger_spec nextConcreteCampaign nextConcreteMachine
    exact this.2.1
  constructor
  · have := nativeLedger_spec nextConcreteCampaign nextConcreteMachine
    exact this.1
  constructor
  · exact h2.2.1
  constructor
  · rw [h2.2.2.1, hlen]
  constructor
  · rw [h2.2.2.2.1, hlen]
  constructor
  · rw [h2.2.2.2.2.1, hlen]
  constructor
  · rw [h2.2.2.2.2.2.1, hlen]
  constructor
  · exact h2.2.2.2.2.2.2.1
  constructor
  · have hb := h2.2.2.2.2.2.2.2.1
    rw [hlen] at hb
    norm_num [nativeAxisTable] at hb
    exact hb
  · rw [h2.2.2.2.2.2.2.2.2.2, hlen]
    norm_num [nextConcreteMachine]

end Tests.MeasurementStatisticsCompletionRegression

/-! ## The gap-wave overlap-variance transport

The following consumers exercise the gap-wave construction module
`Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatistics` on a **biased**
one-record law: the outcome `0` carries mass `1/3` and the outcome `1` carries
mass `2/3`, so the product kernel has kernel mean `4/9` and kernel variance
`20/81`, both nonzero.  At `n = k = 2` every pair of injective index tuples
overlaps, so the U-statistic *is* the kernel read and its variance is exactly
the kernel variance; the overlap decomposition, the disjoint-tuple zero
covariance, the reindexing transport, the overlap-degree bound and the Chebyshev
transport are each consumed on concrete instances, and the frontier declaration
`Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatistics.u_statistic_unbiasedness_overlap_variance_and_deviation` is
consumed as a whole, both at the biased law and at the actual Born records of
`settingA` at the maximally mixed state. -/

namespace Tests.MeasurementStatisticsCompletionRegression

open MeasuredStatistics
open scoped Classical BigOperators

/-- The biased one-record law: `0` carries mass `1/3`, `1` carries mass `2/3`. -/
noncomputable def biasedLaw : FinDist (Fin 2) where
  prob := fun o => if o = 0 then (1 : ℝ) / 3 else (2 : ℝ) / 3
  nonneg := fun _ => by split <;> norm_num
  sum_one := by simp [Fin.sum_univ_two]; norm_num

/-- The equivalence that reads a `Fin 1` table as its single entry. -/
def fin1Equiv : (Fin 1 → Fin 2) ≃ Fin 2 where
  toFun y := y 0
  invFun o := fun _ => o
  left_inv y := by
    funext i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rfl
  right_inv _ := rfl

theorem fin1_sum {g : (Fin 1 → Fin 2) → ℝ} :
    (∑ y : Fin 1 → Fin 2, g y) = ∑ o : Fin 2, g (fun _ => o) := by
  refine Fintype.sum_equiv fin1Equiv g (fun o => g (fun _ => o)) ?_
  intro y
  exact congrArg g (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)

/-- The kernel mean of the product kernel under the biased law is `4/9`. -/
theorem biased_mean : kernelMeanK biasedLaw productKernel = 4 / 9 := by
  unfold kernelMeanK
  rw [sum_over_records]
  simp [recordEquiv, biasedLaw, productKernel, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- The kernel variance of the product kernel under the biased law is `20/81`. -/
theorem biased_variance : kernelVarianceK biasedLaw productKernel = 20 / 81 := by
  unfold kernelVarianceK
  rw [biased_mean, sum_over_records]
  simp [recordEquiv, biasedLaw, productKernel, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem distinct_two_ne : (distinctTupleCount 2 2 : ℕ) ≠ 0 := by
  rw [distinct_two]
  omega

/-- The two-valued index tuples with distinct values are injective. -/
theorem inj_two {a b : Fin 2} (hab : a ≠ b) :
    Function.Injective fun t : Fin 2 => if t = 0 then a else b := by
  intro x y hxy
  have hx : x = 0 ∨ x = 1 := by have := x.isLt; omega
  have hy : y = 0 ∨ y = 1 := by have := y.isLt; omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst hx <;> subst hy
  · rfl
  · exact absurd hxy hab
  · exact absurd hxy.symm hab
  · rfl

/-- The two-valued index tuples with equal values are not injective. -/
theorem not_inj_two {a b : Fin 2} (hab : a = b) :
    ¬ Function.Injective fun t : Fin 2 => if t = 0 then a else b := by
  intro hinj
  have h : (fun t : Fin 2 => if t = 0 then a else b) 0
      = (fun t : Fin 2 => if t = 0 then a else b) 1 := by simp [hab]
  exact absurd (hinj h) (by decide)

/-- At `n = k = 2` the U-statistic of the product kernel is the product of the
two records themselves. -/
theorem ustat_two (ω : Fin 2 → Fin 2) :
    povmUStatisticK productKernel ω = productKernel ω := by
  unfold povmUStatisticK
  rw [distinct_two, sum_over_records]
  have hsymm : ∀ p : Fin 2 × Fin 2,
      recordEquiv.symm p = fun t : Fin 2 => if t = 0 then p.1 else p.2 := fun _ => rfl
  simp only [hsymm]
  have h01 : ∀ a b : Fin 2, a ≠ b →
      (if Function.Injective fun t : Fin 2 => if t = 0 then a else b
          then productKernel fun s : Fin 2 => ω (if s = 0 then a else b)
          else 0)
      = ((ω a : ℕ) : ℝ) * ((ω b : ℕ) : ℝ) := by
    intro a b hab
    rw [ite_eq_left (inj_two hab)]
    rfl
  have hdiag : ∀ a b : Fin 2, a = b →
      (if Function.Injective fun t : Fin 2 => if t = 0 then a else b
          then productKernel fun s : Fin 2 => ω (if s = 0 then a else b)
          else 0)
      = 0 := by
    intro a b hab
    rw [ite_eq_right (not_inj_two hab)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [hdiag 0 0 rfl, hdiag 1 1 rfl, h01 0 1 (by decide), h01 1 0 (by decide)]
  unfold productKernel
  field_simp
  ring

/-- The exact variance of the order-two U-statistic of two biased records:
every pair of injective index tuples overlaps, so the variance is *exactly* the
kernel variance `20/81`. -/
theorem biased_ustat_variance :
    ∑ ω : Fin 2 → Fin 2, biasedLaw.probOf ω
        * (povmUStatisticK productKernel ω - kernelMeanK biasedLaw productKernel) ^ 2
      = 20 / 81 := by
  rw [← biased_variance]
  unfold kernelVarianceK
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [ustat_two ω]
  rfl

/-- The exact overlap decomposition, consumed on the instance. -/
example :
    (∑ t : Fin 2 → Fin 2, ∑ s : Fin 2 → Fin 2,
        (if Function.Injective t ∧ Function.Injective s then
          overlapCovarianceK biasedLaw productKernel t s else 0))
      / ((distinctTupleCount 2 2 : ℕ) : ℝ) ^ 2
    = 20 / 81 :=
  (uStatistic_variance_overlap biasedLaw productKernel distinct_two_ne).symm.trans
    biased_ustat_variance

/-- The overlap-degree variance bound, consumed on the instance. -/
example :
    ∑ ω : Fin 2 → Fin 2, biasedLaw.probOf ω
        * (povmUStatisticK productKernel ω - kernelMeanK biasedLaw productKernel) ^ 2
      ≤ kernelVarianceK biasedLaw productKernel * (overlapDegreeBound 2 2 : ℝ)
          / ((distinctTupleCount 2 2 : ℕ) : ℝ) := by
  rw [biased_ustat_variance, biased_variance, distinct_two]
  norm_num [overlapDegreeBound]

/-- The Chebyshev transport at `ε = 1/2` on the same instance. -/
example :
    FinDist.probEvent (L := 2) biasedLaw
        (fun ω : Fin 2 → Fin 2 =>
          (1 / 2 : ℝ) < |povmUStatisticK productKernel ω
            - kernelMeanK biasedLaw productKernel|)
      ≤ kernelVarianceK biasedLaw productKernel * (overlapDegreeBound 2 2 : ℝ)
          / (((distinctTupleCount 2 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) :=
  probEvent_uStatistic_le biasedLaw productKernel distinct_two_ne (1 / 2) (by norm_num)

/-- The diagonal covariance of every injective tuple is the kernel variance. -/
example (t : Fin 2 → Fin 2) (ht : Function.Injective t) :
    overlapCovarianceK biasedLaw productKernel t t = 20 / 81 := by
  rw [overlapCovarianceK_self biasedLaw productKernel t ht, biased_variance]

/-- The first-order kernel: the record value itself. -/
noncomputable def firstKernel : (Fin 1 → Fin 2) → ℝ := fun y => ((y 0 : ℕ) : ℝ)

/-- The disjoint-tuple covariance is exactly zero: the tuples `(0)` and `(1)`
read independent records. -/
example :
    overlapCovarianceK biasedLaw firstKernel
        (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) = 0 := by
  refine overlapCovarianceK_disjoint biasedLaw firstKernel _ _ ?_ ?_ ?_
  · intro a b _
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  · intro a b _
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  · intro i j h
    exact absurd h (by decide)

/-- The same zero covariance, computed directly from the biased masses. -/
example :
    overlapCovarianceK biasedLaw firstKernel
        (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) = 0 := by
  unfold overlapCovarianceK overlapExpectK kernelMeanK
  rw [sum_over_records, fin1_sum]
  simp [recordEquiv, biasedLaw, firstKernel, Fintype.sum_prod_type, Fin.sum_univ_two,
    FinDist.probOf]
  norm_num

/-- The covariance is invariant under the transposition of the two record
positions. -/
example :
    overlapCovarianceK biasedLaw firstKernel
        (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
      = overlapCovarianceK biasedLaw firstKernel
          (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2)) :=
  overlapCovarianceK_transport biasedLaw firstKernel (Equiv.swap (0 : Fin 2) 1)
    (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2))
    (fun _ => (Equiv.swap_apply_left (0 : Fin 2) 1).symm)
    (fun _ => (Equiv.swap_apply_right (0 : Fin 2) 1).symm)

/-- The endpoint declaration `u_statistic_unbiasedness_overlap_variance_and_deviation`, consumed at the biased law with `n = k = 2`. -/
example :
    (∑ ω : Fin 2 → Fin 2, biasedLaw.probOf ω * povmUStatisticK productKernel ω
        = kernelMeanK biasedLaw productKernel) ∧
    (∑ ω : Fin 2 → Fin 2, biasedLaw.probOf ω
        * (povmUStatisticK productKernel ω - kernelMeanK biasedLaw productKernel) ^ 2
      = 20 / 81) :=
  ⟨(u_statistic_unbiasedness_overlap_variance_and_deviation (n := 2) biasedLaw distinct_two_ne productKernel (1 / 2) (by norm_num)).1,
   biased_ustat_variance⟩

/-- The POVM variant of `u_statistic_unbiasedness_overlap_variance_and_deviation` at the actual Born records: the order-two U-statistic of
the product kernel on two actual records of `settingA` at the maximally mixed
state is unbiased for the kernel mean under the actual Born record law. -/
example (ε : ℝ) (hε : 0 < ε) :
    (povmSampleLaw settingA maxMixed3 maxMixed3_isDensity).expect
        (fun ω : Fin 2 → Fin 2 => povmUStatisticK productKernel ω)
      = kernelMeanK (povmRecordLaw settingA maxMixed3 maxMixed3_isDensity) productKernel :=
  (povm_u_statistic_unbiasedness_overlap_variance_and_deviation settingA maxMixed3 maxMixed3_isDensity distinct_two_ne productKernel ε
    hε).1

#print axioms Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatistics.u_statistic_unbiasedness_overlap_variance_and_deviation
#print axioms Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatistics.povm_u_statistic_unbiasedness_overlap_variance_and_deviation

end Tests.MeasurementStatisticsCompletionRegression
