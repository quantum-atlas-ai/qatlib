/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.SpinorSampling.Model.BornCurrentRecords
public import Qatlib.Concepts.SpinorSampling.Matching.HighConfidenceOriginal
public import Qatlib.Concepts.SpinorSampling.Retained.LowSpinOriginal
public import Qatlib.Concepts.SpinorSampling.Retained.LowSpinAccounting
public import Qatlib.Concepts.SpinorSampling.FiniteExecution.ParameterEncoding

@[expose] public section


open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.SCWFFullLoss

section
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open scoped BigOperators
variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

omit [DecidableEq S] in
/-- Complete fixed-source statement `SCWFPreliminary.spinor_discrete_loss_eq`; every original binder, hypothesis, and output is retained. -/
theorem complete_BornCurrentRecords_spinor_discrete_loss_eq {d : ℕ} (a b c k : S → ℝ)
    (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1) (u : Fin d → S → ℝ)
    (e : Fin d → S ≃ S) (h κ lam : ℝ) (hh : h ≠ 0) (hκ : κ ≠ 0) :
    spinorDiscreteLoss a b c k u e h κ lam =
      implementedResidualLoss (spinorCurrentMean a b c k e) u (pauliField a b c k)
        (fun j => (e j).trans (e j)) (1/h) (1/κ) (lam^2/(2*h^2)) := by
  exact Qatlib.Concepts.SpinorSampling.Model.spinor_discrete_loss_eq a b c k hz u e h κ lam hh hκ
end

section
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

set_option synthInstance.maxSize 1024 in
/-- Complete fixed-source statement `SCWFPreliminary.circuit_executed_plan_accuracy`; every original binder, hypothesis, and output is retained. -/
theorem complete_BornCurrentRecords_circuit_executed_plan_accuracy {d r : ℕ} (κ lam U η δ eb : ℚ) (coef : CoefficientCandidateQ)
    (hc : coefficientsGeneratedQ d (2^r) κ lam U η=some coef)
    (hd : 0 < d) (hκ : 0 < κ) (hU : 0 ≤ U) (hη : 0 < η) (hδ : 0 < δ)
    (heb0 : 0 ≤ eb) (heb : eb ≤ coef.maxTargetError) (hγ : 0 < coef.gamma)
    (a b c k : (Fin d → Fin (2^r)) → ℝ) (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1)
    (u : Fin d → (Fin d → Fin (2^r)) → ℝ) (û : Fin d → (Fin d → Fin (2^r)) → ℚ)
    (hu : ∀ j x, |u j x| ≤ (U : ℝ)) (htarget : ∀ j x, |(û j x : ℝ)-u j x| ≤ (eb : ℝ)) :
    let p := samplePlanQ d r coef.alpha coef.beta (U+eb) coef.gamma η δ
    let e := periodicUnitShift d (2^r)
    finiteBadMass (circuitTotalRecordLaw a b c k hz e p.velocityRecords p.velocityBlocks p.spinRecords p.spinBlocks)
      (fun z => (totalMedianOutputQ (2^(d*r)) û (fun j => periodicDoubleShift d (2^r) j) coef.alpha coef.beta (U+eb) coef.gamma z : ℝ))
      (spinorDiscreteLoss a b c k u e (2*Real.pi/((2^r : ℕ) : ℝ)) (κ : ℝ) (lam : ℝ)) (η : ℝ) ≤ (δ : ℝ) := by
  exact Qatlib.Concepts.SpinorSampling.Model.circuit_executed_plan_accuracy κ lam U η δ eb coef hc hd hκ hU hη hδ heb0 heb hγ a b c k hz u û hu htarget
end

section
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

set_option synthInstance.maxSize 1024 in
/-- Complete fixed-source statement `SCWFPreliminary.circuit_executed_plan_accuracy_zero_spin`; every original binder, hypothesis, and output is retained. -/
theorem complete_BornCurrentRecords_circuit_executed_plan_accuracy_zero_spin {d r : ℕ} (κ lam U η δ eb : ℚ) (coef : CoefficientCandidateQ)
    (hc : coefficientsGeneratedQ d (2^r) κ lam U η=some coef)
    (hd : 0 < d) (hκ : 0 < κ) (hU : 0 ≤ U) (hη : 0 < η) (hδ : 0 < δ)
    (heb0 : 0 ≤ eb) (heb : eb ≤ coef.maxTargetError) (hγ : coef.gamma=0)
    (a b c k : (Fin d → Fin (2^r)) → ℝ) (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1)
    (u : Fin d → (Fin d → Fin (2^r)) → ℝ) (û : Fin d → (Fin d → Fin (2^r)) → ℚ)
    (hu : ∀ j x, |u j x| ≤ (U : ℝ)) (htarget : ∀ j x, |(û j x : ℝ)-u j x| ≤ (eb : ℝ)) :
    let p := samplePlanQ d r coef.alpha coef.beta (U+eb) coef.gamma η δ
    let e := periodicUnitShift d (2^r)
    finiteBadMass (circuitVelocityRecordLaw a b c k hz e p.velocityRecords p.velocityBlocks)
      (fun z => (velocityOnlyOutputQ (2^(d*r)) û coef.alpha coef.beta (U+eb) z : ℝ))
      (spinorDiscreteLoss a b c k u e (2*Real.pi/((2^r : ℕ) : ℝ)) (κ : ℝ) (lam : ℝ)) (η : ℝ) ≤ (δ : ℝ)/2 := by
  exact Qatlib.Concepts.SpinorSampling.Model.circuit_executed_plan_accuracy_zero_spin κ lam U η δ eb coef hc hd hκ hU hη hδ heb0 heb hγ a b c k hz u û hu htarget
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.Matching.Matched
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open Qatlib.Concepts.SpinorSampling.FiniteExecution.ParameterEncoding

/-- Complete fixed-source statement `SCWFPreliminary.Matched.generated_high_confidence_original_accuracy`; every original binder, hypothesis, and output is retained. -/
theorem complete_HighConfidenceOriginal_generated_high_confidence_original_accuracy {d r : ℕ}
    (κ lam U η δ eb : ℚ) (coef : CoefficientCandidateQ)
    (hc : coefficientsGeneratedQ d (2^r) κ lam U η=some coef)
    (hd : 0<d) (hκ : 0<κ) (hU : 0≤U) (hη : 0<η) (hδ : 0<δ) (hδ1 : δ<1)
    (heb0 : 0≤eb) (heb : eb≤coef.maxTargetError)
    (a b c k : (Fin d → Fin (2^r)) → ℝ) (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1)
    (u : Fin d → (Fin d → Fin (2^r)) → ℝ)
    (û : Fin d → (Fin d → Fin (2^r)) → ℚ)
    (hu : ∀ j x, |u j x|≤(U : ℝ)) (htarget : ∀ j x, |(û j x : ℝ)-u j x|≤(eb : ℝ)) :
    let p := gridHighConfidencePlanQ d r coef.alpha coef.beta (U+eb) coef.gamma η δ
    finiteBadMass (nativeHighConfidenceLaw d r p a b c k hz)
      (fun z => (highConfidenceOutputQ p û (fun j => periodicDoubleShift d (2^r) j)
        coef.alpha coef.beta (U+eb) coef.gamma z : ℝ))
      (spinorDiscreteLoss a b c k u (periodicUnitShift d (2^r))
        (2*Real.pi/((2^r : ℕ) : ℝ)) (κ : ℝ) (lam : ℝ)) (η : ℝ)≤(δ : ℝ) := by
  exact Qatlib.Concepts.SpinorSampling.Matching.Matched.generated_high_confidence_original_accuracy κ lam U η δ eb coef hc hd hκ hU hη hδ hδ1 heb0 heb a b c k hz u û hu htarget
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.Matching.Matched
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open Qatlib.Concepts.SpinorSampling.FiniteExecution.ParameterEncoding

/-- Complete fixed-source statement `SCWFPreliminary.Matched.enclosed_high_confidence_original_accuracy`; every original binder, hypothesis, and output is retained. -/
theorem complete_HighConfidenceOriginal_enclosed_high_confidence_original_accuracy {d r : ℕ} (box : PhysicalBoxQ) (U η0 δ0 eb : ℚ)
    (κ lam η δ : ℝ) (coef : CoefficientCandidateQ)
    (hc : coefficientsGeneratedQ d (2^r) (kappaApproxQ box) (lambdaApproxQ box) U (η0/2)=some coef)
    (hd : 0<d) (hklo : 0<box.kappa.lo) (hU : 0≤U) (hη0 : 0<η0) (hδ0 : 0<δ0) (hδ01 : δ0<1)
    (heb0 : 0≤eb) (heb : eb≤coef.maxTargetError)
    (hκlo : (box.kappa.lo : ℝ)≤κ) (hκhi : κ≤(box.kappa.hi : ℝ))
    (hlam0 : 0≤lam) (hlamlo : (box.lambda.lo : ℝ)≤lam) (hlamhi : lam≤(box.lambda.hi : ℝ))
    (hbudget : parameterBiasQ d r U box≤η0/2) (hη : (η0 : ℝ)≤η) (hδ : (δ0 : ℝ)≤δ)
    (a b c k : (Fin d → Fin (2^r)) → ℝ) (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1)
    (u : Fin d → (Fin d → Fin (2^r)) → ℝ) (û : Fin d → (Fin d → Fin (2^r)) → ℚ)
    (hu : ∀ j x, |u j x|≤(U : ℝ)) (htarget : ∀ j x, |(û j x : ℝ)-u j x|≤(eb : ℝ)) :
    let p := gridHighConfidencePlanQ d r coef.alpha coef.beta (U+eb) coef.gamma (η0/2) δ0
    finiteBadMass (nativeHighConfidenceLaw d r p a b c k hz)
      (fun z => (highConfidenceOutputQ p û (fun j => periodicDoubleShift d (2^r) j)
        coef.alpha coef.beta (U+eb) coef.gamma z : ℝ))
      (spinorDiscreteLoss a b c k u (periodicUnitShift d (2^r))
        (2*Real.pi/((2^r : ℕ) : ℝ)) κ lam) η≤δ := by
  exact Qatlib.Concepts.SpinorSampling.Matching.Matched.enclosed_high_confidence_original_accuracy box U η0 δ0 eb κ lam η δ coef hc hd hklo hU hη0 hδ0 hδ01 heb0 heb hκlo hκhi hlam0 hlamlo hlamhi hbudget hη hδ a b c k hz u û hu htarget
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open Qatlib.Concepts.SpinorSampling.FiniteExecution.ParameterEncoding
open Qatlib.Concepts.SpinorSampling.Matching.Matched

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.generated_low_spin_original_accuracy`; every original binder, hypothesis, and output is retained. -/
theorem complete_LowSpinOriginal_generated_low_spin_original_accuracy {d r : ℕ}
    (κ lam U η δ eb p₀ : ℚ) (coef : CoefficientCandidateQ)
    (hc : coefficientsGeneratedQ d (2^r) κ lam U η=some coef)
    (hd : 0<d) (hκ : 0<κ) (hU : 0≤U) (hη : 0<η) (hδ : 0<δ) (hδ1 : δ<1)
    (heb0 : 0≤eb) (heb : eb≤coef.maxTargetError)
    (a b c k : (Fin d → Fin (2^r)) → ℝ) (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1)
    (u : Fin d → (Fin d → Fin (2^r)) → ℝ)
    (û : Fin d → (Fin d → Fin (2^r)) → ℚ)
    (hu : ∀ j x, |u j x|≤(U : ℝ)) (htarget : ∀ j x, |(û j x : ℝ)-u j x|≤(eb : ℝ))
    (hp : 0≤p₀) (hp1 : p₀≤1/2)
    (hmean : coef.gamma≠0 → ∀ j,bellMean a b c k (periodicDoubleShift d (2^r) j)≤(p₀ : ℝ)) :
    let p := lowSpinPlanQ (2^r) d (2^(d*r)) ((2^((d*r+1)/2) : ℕ) : ℚ)
      coef.alpha coef.beta (U+eb) coef.gamma η δ p₀
    finiteBadMass (nativeLowSpinLaw d r p a b c k hz)
      (fun z => (lowSpinOutputQ p û (fun j => periodicDoubleShift d (2^r) j)
        coef.alpha coef.beta (U+eb) coef.gamma z : ℝ))
      (spinorDiscreteLoss a b c k u (periodicUnitShift d (2^r))
        (2*Real.pi/((2^r : ℕ) : ℝ)) (κ : ℝ) (lam : ℝ)) (η : ℝ)≤(δ : ℝ) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.generated_low_spin_original_accuracy κ lam U η δ eb p₀ coef hc hd hκ hU hη hδ hδ1 heb0 heb a b c k hz u û hu htarget hp hp1 hmean
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open Qatlib.Concepts.SpinorSampling.FiniteExecution.ParameterEncoding
open Qatlib.Concepts.SpinorSampling.Matching.Matched

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.enclosed_low_spin_original_accuracy`; every original binder, hypothesis, and output is retained. -/
theorem complete_LowSpinOriginal_enclosed_low_spin_original_accuracy {d r : ℕ} (box : PhysicalBoxQ) (U η0 δ0 eb p₀ : ℚ)
    (κ lam η δ : ℝ) (coef : CoefficientCandidateQ)
    (hc : coefficientsGeneratedQ d (2^r) (kappaApproxQ box) (lambdaApproxQ box) U (η0/2)=some coef)
    (hd : 0<d) (hklo : 0<box.kappa.lo) (hU : 0≤U) (hη0 : 0<η0) (hδ0 : 0<δ0) (hδ01 : δ0<1)
    (heb0 : 0≤eb) (heb : eb≤coef.maxTargetError)
    (hκlo : (box.kappa.lo : ℝ)≤κ) (hκhi : κ≤(box.kappa.hi : ℝ))
    (hlam0 : 0≤lam) (hlamlo : (box.lambda.lo : ℝ)≤lam) (hlamhi : lam≤(box.lambda.hi : ℝ))
    (hbudget : parameterBiasQ d r U box≤η0/2) (hη : (η0 : ℝ)≤η) (hδ : (δ0 : ℝ)≤δ)
    (a b c k : (Fin d → Fin (2^r)) → ℝ) (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1)
    (u : Fin d → (Fin d → Fin (2^r)) → ℝ) (û : Fin d → (Fin d → Fin (2^r)) → ℚ)
    (hu : ∀ j x, |u j x|≤(U : ℝ)) (htarget : ∀ j x, |(û j x : ℝ)-u j x|≤(eb : ℝ))
    (hp : 0≤p₀) (hp1 : p₀≤1/2)
    (hmean : coef.gamma≠0 → ∀ j,bellMean a b c k (periodicDoubleShift d (2^r) j)≤(p₀ : ℝ)) :
    let p := lowSpinPlanQ (2^r) d (2^(d*r)) ((2^((d*r+1)/2) : ℕ) : ℚ)
      coef.alpha coef.beta (U+eb) coef.gamma (η0/2) δ0 p₀
    finiteBadMass (nativeLowSpinLaw d r p a b c k hz)
      (fun z => (lowSpinOutputQ p û (fun j => periodicDoubleShift d (2^r) j)
        coef.alpha coef.beta (U+eb) coef.gamma z : ℝ))
      (spinorDiscreteLoss a b c k u (periodicUnitShift d (2^r))
        (2*Real.pi/((2^r : ℕ) : ℝ)) κ lam) η≤δ := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.enclosed_low_spin_original_accuracy box U η0 δ0 eb p₀ κ lam η δ coef hc hd hklo hU hη0 hδ0 hδ01 heb0 heb hκlo hκhi hlam0 hlamlo hlamhi hbudget hη hδ a b c k hz u û hu htarget hp hp1 hmean
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical
open Matched ParameterEncoding
variable {S : Type} [Fintype S] [LinearOrder S] {d : ℕ}

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.executed_low_spin_original_guarantees`; every original binder, hypothesis, and output is retained. -/
theorem complete_LowSpinAccounting_executed_low_spin_original_guarantees {d r : ℕ}
    [LinearOrder (Fin d → Fin (2^r))]
    (κ lam U η δ eb p₀ : ℚ) (coef : CoefficientCandidateQ)
    (hc : coefficientsGeneratedQ d (2^r) κ lam U η=some coef)
    (hd : 0<d) (hκ : 0<κ) (hU : 0≤U) (hη : 0<η) (hδ : 0<δ) (hδ1 : δ<1)
    (heb0 : 0≤eb) (heb : eb≤coef.maxTargetError)
    (a b c k : (Fin d → Fin (2^r)) → ℝ) (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1)
    (u : Fin d → (Fin d → Fin (2^r)) → ℝ) (û : Fin d → (Fin d → Fin (2^r)) → ℚ)
    (hu : ∀ j x, |u j x|≤(U : ℝ)) (htarget : ∀ j x, |(û j x : ℝ)-u j x|≤(eb : ℝ))
    (hp : 0≤p₀) (hp1 : p₀≤1/2)
    (hmean : coef.gamma≠0 → ∀ j,bellMean a b c k (periodicDoubleShift d (2^r) j)≤(p₀ : ℝ)) :
    let p := lowSpinPlanQ (2^r) d (2^(d*r)) ((2^((d*r+1)/2) : ℕ) : ℚ)
      coef.alpha coef.beta (U+eb) coef.gamma η δ p₀
    (∀ z : LowSpinData (Fin d → Fin (2^r)) d (periodicDoubleShift d (2^r)) p,
      let out := executeLowSpinQ p û (periodicDoubleShift d (2^r))
        coef.alpha coef.beta (U+eb) coef.gamma z
      out.copies=p.copies ∧ out.targetQueries≤p.targetQueries ∧
        out.uniformSites=(if p.velocity.norm.mode=.sampled then d*p.velocity.norm.queries else 0)) ∧
    finiteBadMass (nativeLowSpinLaw d r p a b c k hz)
      (fun z => ((executeLowSpinQ p û (periodicDoubleShift d (2^r))
        coef.alpha coef.beta (U+eb) coef.gamma z).value : ℝ))
      (spinorDiscreteLoss a b c k u (periodicUnitShift d (2^r))
        (2*Real.pi/((2^r : ℕ) : ℝ)) (κ : ℝ) (lam : ℝ)) (η : ℝ)≤(δ : ℝ) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.executed_low_spin_original_guarantees κ lam U η δ eb p₀ coef hc hd hκ hU hη hδ hδ1 heb0 heb a b c k hz u û hu htarget hp hp1 hmean
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical
open Matched ParameterEncoding
variable {S : Type} [Fintype S] [LinearOrder S] {d : ℕ}

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.executed_enclosed_low_spin_original_accuracy`; every original binder, hypothesis, and output is retained. -/
theorem complete_LowSpinAccounting_executed_enclosed_low_spin_original_accuracy {d r : ℕ}
    [LinearOrder (Fin d → Fin (2^r))] (box : PhysicalBoxQ) (U η0 δ0 eb p₀ : ℚ)
    (κ lam η δ : ℝ) (coef : CoefficientCandidateQ)
    (hc : coefficientsGeneratedQ d (2^r) (kappaApproxQ box) (lambdaApproxQ box) U (η0/2)=some coef)
    (hd : 0<d) (hklo : 0<box.kappa.lo) (hU : 0≤U) (hη0 : 0<η0) (hδ0 : 0<δ0) (hδ01 : δ0<1)
    (heb0 : 0≤eb) (heb : eb≤coef.maxTargetError)
    (hκlo : (box.kappa.lo : ℝ)≤κ) (hκhi : κ≤(box.kappa.hi : ℝ))
    (hlam0 : 0≤lam) (hlamlo : (box.lambda.lo : ℝ)≤lam) (hlamhi : lam≤(box.lambda.hi : ℝ))
    (hbudget : parameterBiasQ d r U box≤η0/2) (hη : (η0 : ℝ)≤η) (hδ : (δ0 : ℝ)≤δ)
    (a b c k : (Fin d → Fin (2^r)) → ℝ) (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1)
    (u : Fin d → (Fin d → Fin (2^r)) → ℝ) (û : Fin d → (Fin d → Fin (2^r)) → ℚ)
    (hu : ∀ j x, |u j x|≤(U : ℝ)) (htarget : ∀ j x, |(û j x : ℝ)-u j x|≤(eb : ℝ))
    (hp : 0≤p₀) (hp1 : p₀≤1/2)
    (hmean : coef.gamma≠0 → ∀ j,bellMean a b c k (periodicDoubleShift d (2^r) j)≤(p₀ : ℝ)) :
    let p := lowSpinPlanQ (2^r) d (2^(d*r)) ((2^((d*r+1)/2) : ℕ) : ℚ)
      coef.alpha coef.beta (U+eb) coef.gamma (η0/2) δ0 p₀
    finiteBadMass (nativeLowSpinLaw d r p a b c k hz)
      (fun z => ((executeLowSpinQ p û (periodicDoubleShift d (2^r))
        coef.alpha coef.beta (U+eb) coef.gamma z).value : ℝ))
      (spinorDiscreteLoss a b c k u (periodicUnitShift d (2^r))
        (2*Real.pi/((2^r : ℕ) : ℝ)) κ lam) η≤δ := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.executed_enclosed_low_spin_original_accuracy box U η0 δ0 eb p₀ κ lam η δ coef hc hd hklo hU hη0 hδ0 hδ01 heb0 heb hκlo hκhi hlam0 hlamlo hlamhi hbudget hη hδ a b c k hz u û hu htarget hp hp1 hmean
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators
open Matched
variable {S : Type} [DecidableEq S] {d : ℕ}
variable [Fintype S] [LinearOrder S]

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.low_spin_executable_eq`; every original binder, hypothesis, and output is retained. -/
theorem complete_LowSpinAccounting_low_spin_executable_eq (p : LowSpinPlanQ) (u : Fin d → S → ℚ)
    (e : Fin d → Equiv.Perm S) (α β U γ : ℚ) (z : LowSpinData S d e p) :
    executeLowSpinExecutableQ p u e α β U γ z=executeLowSpinQ p u e α β U γ z := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.low_spin_executable_eq p u e α β U γ z
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical
open Matched
variable {S : Type} [DecidableEq S] {d : ℕ}
variable [Fintype S]

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.executed_low_spin_query_bound`; every original binder, hypothesis, and output is retained. -/
theorem complete_LowSpinAccounting_executed_low_spin_query_bound [LinearOrder S] (side d : ℕ)
    (rootM α β U γ η δ p₀ : ℚ) (u : Fin d → S → ℚ) (e : Fin d → Equiv.Perm S)
    (z : LowSpinData S d e (lowSpinPlanQ side d (Fintype.card S) rootM α β U γ η δ p₀)) :
    let p := lowSpinPlanQ side d (Fintype.card S) rootM α β U γ η δ p₀
    (executeLowSpinQ p u e α β U γ z).targetQueries≤p.targetQueries := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.executed_low_spin_query_bound side d rootM α β U γ η δ p₀ u e z
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical
open Matched
variable {S : Type} [DecidableEq S] {d : ℕ}
variable [Fintype S]

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.executed_low_spin_uniform_sites`; every original binder, hypothesis, and output is retained. -/
theorem complete_LowSpinAccounting_executed_low_spin_uniform_sites [LinearOrder S] (side d : ℕ)
    (rootM α β U γ η δ p₀ : ℚ) (u : Fin d → S → ℚ) (e : Fin d → Equiv.Perm S)
    (z : LowSpinData S d e (lowSpinPlanQ side d (Fintype.card S) rootM α β U γ η δ p₀)) :
    let p := lowSpinPlanQ side d (Fintype.card S) rootM α β U γ η δ p₀
    (executeLowSpinQ p u e α β U γ z).uniformSites=
      if p.velocity.norm.mode=.sampled then d*p.velocity.norm.queries else 0 := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.executed_low_spin_uniform_sites side d rootM α β U γ η δ p₀ u e z
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.FiniteExecution.ParameterEncoding
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
variable {S : Type*} [Fintype S] [Nonempty S]

/-- Complete fixed-source statement `SCWFPreliminary.ParameterEncoding.physical_box_loss_bias`; every original binder, hypothesis, and output is retained. -/
theorem complete_ParameterEncoding_physical_box_loss_bias {d r : ℕ} (box : PhysicalBoxQ) (U : ℚ)
    (a b c k : S → ℝ) (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1)
    (u : Fin d → S → ℝ) (e : Fin d → S ≃ S) (κ lam : ℝ)
    (hklo : 0 < box.kappa.lo) (hU : 0 ≤ U) (hκlo : (box.kappa.lo : ℝ) ≤ κ)
    (hκhi : κ ≤ (box.kappa.hi : ℝ)) (hlam0 : 0 ≤ lam)
    (hlamlo : (box.lambda.lo : ℝ) ≤ lam) (hlamhi : lam ≤ (box.lambda.hi : ℝ))
    (hu : ∀ j x, |u j x| ≤ (U : ℝ)) :
    |spinorDiscreteLoss a b c k u e (2*Real.pi/((2^r : ℕ) : ℝ))
        (kappaApproxQ box : ℝ) (lambdaApproxQ box : ℝ)-
      spinorDiscreteLoss a b c k u e (2*Real.pi/((2^r : ℕ) : ℝ)) κ lam| ≤
        (parameterBiasQ d r U box : ℝ) := by
  exact Qatlib.Concepts.SpinorSampling.FiniteExecution.ParameterEncoding.physical_box_loss_bias box U a b c k hz u e κ lam hklo hU hκlo hκhi hlam0 hlamlo hlamhi hu
end

end QatlibTests.SCWFFullLoss
