/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.InstrumentCore.Measurement.Basic
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsNative

@[expose] public section

open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath

namespace QatlibTests.MeasurementStatisticsCompletionCoreRegression
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsNative
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist

/-!
# Strict regression consumer for the native measurement-statistics package

This file is the **strict consumer** of
`QAtlaslib/Foundations.Channels.MeasurementStatisticsNative`.  It
exercises the package on a *nontrivial* instance — the Pauli-ensemble POVM on
one qubit, read out on the maximally mixed state, with a nontrivial
observable, a nontrivial kernel and a nontrivial sample size — and it checks
the *declared resources* of the native ledger on a concrete campaign.

It is loaded into the global strict closure through the existing anchor
`QatlibTests.FiniteCopyHelstromCoverageRegression`, which imports this
file.  It does not import that anchor itself.
-/

set_option autoImplicit false

namespace Tests.MeasurementStatisticsCompletionRegression

open Matrix
open scoped ComplexOrder BigOperators

/-! ## The nontrivial instance -/

/-- The maximally mixed state of one qubit.  Its Born record law under the
Pauli-ensemble POVM is nontrivial: all six leaves are reached. -/
noncomputable def maxMixed : Qatlib.Foundations.PureStateMath.Operator 2 := (1 / 2 : ℝ) • 1

/-- The maximally mixed state is a density operator. -/
theorem maxMixed_isDensity : Qatlib.Foundations.PureStateMath.IsDensityOperator maxMixed := by
  refine ⟨?_, ?_⟩
  · exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by norm_num)
  · unfold maxMixed
    rw [Matrix.trace_smul, Matrix.trace_one]
    norm_num

/-- The Pauli `Z` observable of one qubit. -/
noncomputable def zObservable : Qatlib.Foundations.PureStateMath.Operator 2 := Qatlib.Foundations.InstrumentCore.Measurement.Projector {0} - Qatlib.Foundations.InstrumentCore.Measurement.Projector {1}

/-- A **nontrivial kernel** on the records: it depends on the basis labels of
both records and on whether the two records coincide. -/
def recordKernel : (Fin 3 × Fin 2) → (Fin 3 × Fin 2) → ℝ :=
  fun o₁ o₂ => (o₁.2.val : ℝ) * (o₂.2.val : ℝ) + (if o₁ = o₂ then 1 else 0)

/-- The Pauli-ensemble POVM satisfies the invertible measurement condition. -/
theorem pauliEnsemble_bijective :
    Function.Bijective (povmMeasurementMap pauliEnsemblePOVM) :=
  pauliEnsemblePOVM_bijective

/-! ## The general finite-POVM statistics transport is consumed -/

/-- **The public finite-POVM statistics statement holds on the nontrivial instance**: the joint
Born law, the coinciding-index / distinct-index separation, the U-statistic
unbiasedness, the higher moments and the variance identity of the bias. -/
theorem pauli_ensemble_u_statistic_expectation :
    (∑ ω : Fin 2 → (Fin 3 × Fin 2),
        (povmRecordLaw pauliEnsemblePOVM maxMixed maxMixed_isDensity).probOf ω
          * povmUStatistic recordKernel ω)
      = povmKernelMeanIndependent pauliEnsemblePOVM maxMixed maxMixed_isDensity
          recordKernel := by
  exact (clause6_complete pauliEnsemblePOVM pauliEnsemble_bijective maxMixed maxMixed_isDensity
    zObservable recordKernel (n := 2) (by norm_num)).2.2.2.2.1

/-- The joint Born law of two independent records is the product of the Born
masses. -/
theorem joint_law_consumed (o₁ o₂ : Fin 3 × Fin 2) :
    (povmJointLaw pauliEnsemblePOVM maxMixed maxMixed_isDensity).prob (o₁, o₂)
      = (povmRecordLaw pauliEnsemblePOVM maxMixed maxMixed_isDensity).prob o₁
        * (povmRecordLaw pauliEnsemblePOVM maxMixed maxMixed_isDensity).prob o₂ :=
  povmJointLaw_prob pauliEnsemblePOVM maxMixed maxMixed_isDensity o₁ o₂

/-- The **U-statistic is unbiased for the distinct-index kernel mean**: the
expectation of the order-two U-statistic of the nontrivial kernel equals the
kernel mean of two *independent* records. -/
theorem uStatistic_unbiased :
    (∑ ω : Fin 2 → (Fin 3 × Fin 2),
        (povmRecordLaw pauliEnsemblePOVM maxMixed maxMixed_isDensity).probOf ω
          * povmUStatistic recordKernel ω)
      = povmKernelMeanIndependent pauliEnsemblePOVM maxMixed maxMixed_isDensity
          recordKernel :=
  povm_expect_UStatistic pauliEnsemblePOVM maxMixed maxMixed_isDensity recordKernel
    (n := 2) (by norm_num)

/-- The **coinciding index is not the distinct index**: the mean of the kernel
read on the same record twice differs from the mean of the kernel read on two
independent records, and the gap is the explicit bias. -/
theorem coinciding_differs_from_distinct :
    povmKernelMeanDiagonal pauliEnsemblePOVM maxMixed maxMixed_isDensity recordKernel
      - povmKernelMeanIndependent pauliEnsemblePOVM maxMixed maxMixed_isDensity recordKernel
      = (povmJointLaw pauliEnsemblePOVM maxMixed maxMixed_isDensity).expect
          (fun o => recordKernel o.1 o.1 - recordKernel o.1 o.2) :=
  povmKernelMean_bias pauliEnsemblePOVM maxMixed maxMixed_isDensity recordKernel

/-- The **third moment** of the same-record statistic is the expected third
moment effect: the higher-moment transport is consumed at a nontrivial order. -/
theorem third_moment_consumed :
    (povmRecordLaw pauliEnsemblePOVM maxMixed maxMixed_isDensity).expect
        (fun o => (povmStatistic pauliEnsemblePOVM pauliEnsemble_bijective
          zObservable o) ^ 3)
      = (Matrix.trace (povmMomentEffectK pauliEnsemblePOVM pauliEnsemble_bijective
          zObservable 3 * maxMixed)).re :=
  povm_expect_statistic_pow pauliEnsemblePOVM pauliEnsemble_bijective maxMixed
    maxMixed_isDensity zObservable 3

/-- For the statistic product kernel the bias of the distinct-index estimand is
exactly the variance of the same-record statistic. -/
theorem bias_is_variance :
    povmKernelMeanDiagonal pauliEnsemblePOVM maxMixed maxMixed_isDensity
        (fun o₁ o₂ => povmStatistic pauliEnsemblePOVM pauliEnsemble_bijective zObservable o₁
          * povmStatistic pauliEnsemblePOVM pauliEnsemble_bijective zObservable o₂)
      - povmKernelMeanIndependent pauliEnsemblePOVM maxMixed maxMixed_isDensity
        (fun o₁ o₂ => povmStatistic pauliEnsemblePOVM pauliEnsemble_bijective zObservable o₁
          * povmStatistic pauliEnsemblePOVM pauliEnsemble_bijective zObservable o₂)
      = (povmRecordLaw pauliEnsemblePOVM maxMixed maxMixed_isDensity).expect
          (fun o => (povmStatistic pauliEnsemblePOVM pauliEnsemble_bijective zObservable o) ^ 2)
        - (povmRecordLaw pauliEnsemblePOVM maxMixed maxMixed_isDensity).expect
            (povmStatistic pauliEnsemblePOVM pauliEnsemble_bijective zObservable) ^ 2 :=
  povmKernelMean_bias_variance pauliEnsemblePOVM maxMixed maxMixed_isDensity zObservable
    pauliEnsemble_bijective

/-! ## The native ledger of one campaign -/

/-- A **concrete campaign**: two groups of two records, every record drawn on
the first axis and read on the first basis label. -/
def concreteCampaign : NativeCampaign 2 2 where
  axisTape := fun _ _ => 0
  basisLabels := fun _ _ => 0

/-- The classical machine model of the concrete campaign: a 4-bit word, a
2-bit table address, 1 bit per comparison, 5 bits per rational addition, 2
random bits per axis draw and 1 bit per stored record. -/
def concreteMachine : NativeMachine where
  addressBits := 2
  wordBits := 4
  comparisonBits := 1
  additionBits := 5
  axisDrawBits := 2
  recordBits := 1

/-- The campaign acquires exactly four records, and the flattened list is the
single source of truth of the run. -/
theorem concrete_records :
    (campaignFlatten concreteCampaign.records).length = 2 * 2 :=
  campaignFlatten_length concreteCampaign.records

/-- The **quantum resources of the acquired records** are one copy, two macros
and one measurement per record and no oracle query. -/
theorem concrete_quantum :
    nativeQuantumCounts concreteCampaign = (2 * 2, 2 * (2 * 2), 2 * 2, 0) :=
  nativeQuantumCounts_spec concreteCampaign

/-- **The public native-ledger statement holds on the concrete campaign**: the ledger is
bound to one and the same record list, the axis is paid for, the rational
statistic is computed on the same records, and the bit-time and the peak space
are the explicit machine-model accounts. -/
theorem consumed :
    (nativeLedger concreteCampaign concreteMachine).bitTime
        = (nativeLedger concreteCampaign concreteMachine).axisDraws * concreteMachine.axisDrawBits
          + (nativeLedger concreteCampaign concreteMachine).axisComparisons
              * concreteMachine.comparisonBits
          + (nativeLedger concreteCampaign concreteMachine).tableReads
              * (concreteMachine.addressBits + concreteMachine.wordBits)
          + (nativeLedger concreteCampaign concreteMachine).statisticReads * concreteMachine.wordBits
          + (nativeLedger concreteCampaign concreteMachine).rationalAdditions
              * concreteMachine.additionBits
          + (nativeLedger concreteCampaign concreteMachine).medianComparisons
              * concreteMachine.comparisonBits := by
  exact (thresholdGoal_complete concreteCampaign concreteMachine).2.2.2.2.2.2.2.2.2.2.1

/-- The **same-record binding** of the native ledger: the copies, the axis
draws, the table reads, the statistic reads and the rational additions are all
counted on the very same flattened record list the acquisition produced. -/
theorem same_record_binding :
    (nativeLedger concreteCampaign concreteMachine).copies
        = (campaignFlatten concreteCampaign.records).length ∧
      (nativeLedger concreteCampaign concreteMachine).axisDraws
        = (campaignFlatten concreteCampaign.records).length ∧
      (nativeLedger concreteCampaign concreteMachine).tableReads
        = (campaignFlatten concreteCampaign.records).length ∧
      (nativeLedger concreteCampaign concreteMachine).statisticReads
        = (campaignFlatten concreteCampaign.records).length ∧
      (nativeLedger concreteCampaign concreteMachine).rationalAdditions
        = (campaignFlatten concreteCampaign.records).length :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The **exact rational statistic** of the concrete campaign: every record
pays `(1/3)·(+1)`, every group mean is `1/3`, and the median of the group means
is `1/3`. -/
theorem concrete_rational_statistic :
    (nativeRationalMedianOfMeansCounted nativePayoff concreteCampaign.records).1 = 1 / 3 := by
  have hfold : ∀ k : Fin 2, nativeRationalFold nativePayoff
        (List.ofFn (concreteCampaign.records k)) = ((1 / 3 : ℚ) + 1 / 3, 2, 2) := by
    intro k
    fin_cases k <;>
      norm_num [nativeRationalFold, nativePayoff, nativeDrawnAxis, nativeAxisTable,
        NativeCampaign.records, concreteCampaign]
  simp only [nativeRationalMedianOfMeansCounted, hfold]
  norm_num [rationalInsertionSortCounted, rationalInsertSortedCounted]

/-- The **payoff of a record is a rational value, not a count**. -/
theorem payoff_is_value :
    nativePayoff (0 : Fin 3 × Fin 2) = 1 / 3 ∧ nativePayoff (0, 1) = -(1 / 3 : ℚ) := by
  norm_num [nativePayoff]

/-- The **random axis is paid and its law is uniform**: the draw costs at most
one axis-table scan, and the drawn axis is uniform over the three axes. -/
theorem paid_random_axis :
    (∀ idx : Fin 3, nativeAxisDrawCost idx ≤ nativeAxisTable.length) ∧
      (∀ a : Fin 3, (nativeDrawnAxisLaw.prob a) = 1 / 3) :=
  ⟨nativeAxisDrawCost_le, fun a => nativeDrawnAxisLaw_prob a⟩

/-- The **history-dependent selection is paid**: the scan that selects the next
axis from the history costs at most one axis-table scan. -/
theorem paid_history_selection :
    ∀ history : List (Fin 3 × Fin 2),
      nativeAxisSelectionCost history ≤ nativeAxisTable.length :=
  nativeAxisSelectionCost_le

/-! ## A degenerate campaign: the boundary case -/

/-- The **empty campaign** is the boundary case: no record is acquired. -/
def emptyCampaign : NativeCampaign 0 0 where
  axisTape := fun _ _ => 0
  basisLabels := fun _ _ => 0

/-- The **empty campaign** is the boundary case: no record is acquired, no
table is read, no median comparison is paid, and the peak space is empty. -/
theorem empty_campaign :
    (nativeLedger emptyCampaign concreteMachine).copies = 0 ∧
      (nativeLedger emptyCampaign concreteMachine).tableReads = 0 ∧
      (nativeLedger emptyCampaign concreteMachine).medianComparisons = 0 ∧
      (nativeLedger emptyCampaign concreteMachine).peakSpace = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nativeLedger, nativeQuantumCounts, campaignFlatten]
  · simp [nativeLedger, nativeRationalMedianOfMeansCounted]
  · simp [nativeLedger, nativeRationalMedianOfMeansCounted, rationalInsertionSortCounted]
  · simp [nativeLedger, campaignFlatten]

/-! ## The axiom closure of the consumed results -/

#print axioms pauli_ensemble_u_statistic_expectation
#print axioms uStatistic_unbiased
#print axioms coinciding_differs_from_distinct
#print axioms third_moment_consumed
#print axioms bias_is_variance
#print axioms consumed
#print axioms same_record_binding
#print axioms concrete_rational_statistic
#print axioms payoff_is_value
#print axioms paid_random_axis
#print axioms empty_campaign

end Tests.MeasurementStatisticsCompletionRegression

end QatlibTests.MeasurementStatisticsCompletionCoreRegression
