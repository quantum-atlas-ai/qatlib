/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.PaidFiniteOutput

@[expose] public section


open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical
namespace QatlibTests.SCWFNullComparatorFiniteOutput
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin

/-- Every original valid public parameter tuple returns an actual finite rational plan without inspecting the unknown field. -/
theorem actual_finite_plan_total (d r : ℕ) (lam beta : ℚ)
    (hd : d=2 ∨ d=3) (hr : 2≤r) (hlam : 0<lam) (hbeta : 0<beta) :
    ∃ c, paidPairPlanQ d r lam beta=some c :=
  paidPairPlanQ_total d r lam beta hd hr hlam hbeta

/-- The same executable finite return has uniform bias at most beta for the literal complete original current-plus-spin loss on every normalized physical field. -/
theorem full_original_loss_finite_bias (d r : ℕ) (lam beta : ℚ) (c : InverseSquareQ)
    (hc : paidPairPlanQ d r lam beta=some c)
    (ψ : (Fin d → Fin (2^r)) → Bool → ℂ) (hψ : ∀ x, qubitMass (ψ x)=1) :
    |(paidPairLaw.{0} d r ψ hψ).expect (fun z => (paidPairOutputQ d r lam c z : ℝ))-
      spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
        (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/((2^r : ℕ) : ℝ)) 1 (lam : ℝ)|≤(beta : ℝ) :=
  paidPairOutputQ_bias d r lam beta c hc ψ hψ

/-- Original zero full loss itself gives exact zero finite-output mean and variance 8dM q-squared, with the relative bound and no added beta-squared term. -/
theorem full_original_loss_finite_null_variance (d r : ℕ) (lam beta : ℚ) (c : InverseSquareQ)
    (hc : paidPairPlanQ d r lam beta=some c)
    (ψ : (Fin d → Fin (2^r)) → Bool → ℂ) (hψ : ∀ x, qubitMass (ψ x)=1)
    (hzero : spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
      (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/((2^r : ℕ) : ℝ)) 1 (lam : ℝ)=0) :
    (paidPairLaw.{0} d r ψ hψ).expect (fun z => (paidPairOutputQ d r lam c z : ℝ))=0 ∧
    (paidPairLaw.{0} d r ψ hψ).variance (fun z => (paidPairOutputQ d r lam c z : ℝ))=
      8*(d : ℝ)*(paidGridSize d r : ℝ)*(c.value : ℝ)^2 ∧
    (paidPairLaw.{0} d r ψ hψ).variance (fun z => (paidPairOutputQ d r lam c z : ℝ))≤
      32*(d : ℝ)*(paidGridSize d r : ℝ)/(2*Real.pi/((2^r : ℕ) : ℝ))^4 :=
  paidPairOutputQ_null_variance d r lam beta c hc ψ hψ hzero

/-- Every individual finite observation already has the advertised original-unit error; no probability or moment assumption is supplied. -/
theorem every_finite_output_error (d r : ℕ) (lam beta : ℚ) (c : InverseSquareQ)
    (hc : paidPairPlanQ d r lam beta=some c)
    (z : (Bool × Fin 4) × PairObservation.{0} d r) :
    |(paidPairOutputQ d r lam c z : ℝ)-
      paidPairRaw d r (lam : ℝ) z/(2*Real.pi/((2^r : ℕ) : ℝ))^2|≤(beta : ℝ) :=
  paidPairOutputQ_pointwise d r lam beta c hc z

end QatlibTests.SCWFNullComparatorFiniteOutput
