/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.PaidMixture

@[expose] public section


open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical
namespace QatlibTests.SCWFNullComparatorOriginalLoss
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin

/-- The actual selected two-copy experiment estimates the literal full original current-plus-spin loss for every normalized dyadic field, including all padded directions and address misses. -/
theorem full_original_loss_mean (d r : ℕ) (hd : d=2 ∨ d=3)
    (ψ : (Fin d → Fin (2^r)) → Bool → ℂ) (hψ : ∀ x, qubitMass (ψ x)=1)
    (h lam : ℝ) (hh : h≠0) :
    (paidPairLaw d r ψ hψ).expect (paidPairRaw d r lam)/h^2 =
      spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
        (fun _ _ => 0) (periodicUnitShift d (2^r)) h 1 lam :=
  paidPairRaw_original_loss d r hd ψ hψ h lam hh

/-- Zero complete original loss itself gives exact zero mean and raw second moment 8dM for the same selected two-copy law, without separately assumed current or Bell moments. -/
theorem all_original_null_moments (d r : ℕ) (hd : d=2 ∨ d=3)
    (ψ : (Fin d → Fin (2^r)) → Bool → ℂ) (hψ : ∀ x, qubitMass (ψ x)=1)
    (h lam : ℝ) (hh : h≠0) (hlam : 0<lam)
    (hzero : spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
      (fun _ _ => 0) (periodicUnitShift d (2^r)) h 1 lam=0) :
    (paidPairLaw d r ψ hψ).expect (paidPairRaw d r lam)=0 ∧
    (paidPairLaw d r ψ hψ).expect (fun z => (paidPairRaw d r lam z)^2)=
      8*(d : ℝ)*(Fintype.card (Fin d → Fin (2^r)) : ℝ) :=
  paidPairRaw_null_moments d r hd ψ hψ h lam hh hlam hzero

end QatlibTests.SCWFNullComparatorOriginalLoss
