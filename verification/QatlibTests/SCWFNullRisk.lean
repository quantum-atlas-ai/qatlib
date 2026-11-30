/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.DyadicRisk
public import Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.AdaptivePOVM

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators ComplexOrder HermitianMat
namespace QatlibTests.SCWFNullRisk
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk
open Qatlib.Foundations.FiniteStats.BornEstimator
open Qatlib.Concepts.SpinorSampling.Model
local instance (d N : ℕ) : DecidableEq (Fin d → Fin N) := Classical.decEq _

/-- The strict consumer states the complete original physical loss, all two-copy separable-measurement binders, the original dyadic range and the necessary beta<S side condition. -/
theorem bounded_bias_full_original_null_variance {O K : Type*} [Fintype O] [Fintype K]
    (d r : ℕ) (hd : d=2 ∨ d=3) (hr : 2 ≤ r)
    (P : POVM O (((Fin d → Fin (2^r)) × Fin 2) × ((Fin d → Fin (2^r)) × Fin 2)))
    (E F : O → K → HermitianMat ((Fin d → Fin (2^r)) × Fin 2) ℂ)
    (hE : ∀ o k, 0 ≤ E o k) (hF : ∀ o k, 0 ≤ F o k)
    (hsep : ∀ o, P.mats o = ∑ k, E o k ⊗ₖ F o k)
    (lam p0 beta : ℝ) (hp0 : (Real.sin (2*Real.pi/(2^r : ℕ)))^2/2 ≤ p0)
    (hbeta : 0 ≤ beta)
    (hsmall : beta < lam^2*(Real.sin (2*Real.pi/(2^r : ℕ)))^2/(2*Real.pi/(2^r : ℕ))^2)
    (y : O → ℝ)
    (hbias : ∀ ψ : (Fin d → Fin (2^r)) → Bool → ℂ,
      OriginalPeriodicPromise d (2^r) p0 ψ →
      |mean (literalFieldOutcome P ψ) y-
        spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
          (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/(2^r : ℕ)) 1 lam| ≤ beta) :
    ∃ ψ : (Fin d → Fin (2^r)) → Bool → ℂ,
      OriginalPeriodicPromise d (2^r) p0 ψ ∧
      spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
        (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/(2^r : ℕ)) 1 lam = 0 ∧
      (lam^2*(Real.sin (2*Real.pi/(2^r : ℕ)))^2/(2*Real.pi/(2^r : ℕ))^2-beta)^2/24-beta^2 ≤
        variance (literalFieldOutcome P ψ) y :=
  original_dyadic_bounded_bias_null_variance d r hd hr P E F hE hF hsep
    lam p0 beta hp0 hbeta hsmall y hbias

/-- The original complete-loss mean-square error is consumed as the actual squared estimation error on a legal zero-loss input, rather than merely relabeling a second moment. -/
theorem bounded_bias_full_original_null_mse {O K : Type*} [Fintype O] [Fintype K]
    (d r : ℕ) (hd : d=2 ∨ d=3) (hr : 2 ≤ r)
    (P : POVM O (((Fin d → Fin (2^r)) × Fin 2) × ((Fin d → Fin (2^r)) × Fin 2)))
    (E F : O → K → HermitianMat ((Fin d → Fin (2^r)) × Fin 2) ℂ)
    (hE : ∀ o k, 0 ≤ E o k) (hF : ∀ o k, 0 ≤ F o k)
    (hsep : ∀ o, P.mats o = ∑ k, E o k ⊗ₖ F o k)
    (lam p0 beta : ℝ) (hp0 : (Real.sin (2*Real.pi/(2^r : ℕ)))^2/2 ≤ p0)
    (hsmall : beta < lam^2*(Real.sin (2*Real.pi/(2^r : ℕ)))^2/(2*Real.pi/(2^r : ℕ))^2)
    (y : O → ℝ)
    (hbias : ∀ ψ : (Fin d → Fin (2^r)) → Bool → ℂ,
      OriginalPeriodicPromise d (2^r) p0 ψ →
      |mean (literalFieldOutcome P ψ) y-
        spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
          (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/(2^r : ℕ)) 1 lam| ≤ beta) :
    ∃ ψ : (Fin d → Fin (2^r)) → Bool → ℂ,
      OriginalPeriodicPromise d (2^r) p0 ψ ∧
      spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
        (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/(2^r : ℕ)) 1 lam = 0 ∧
      (lam^2*(Real.sin (2*Real.pi/(2^r : ℕ)))^2/(2*Real.pi/(2^r : ℕ))^2-beta)^2/24 ≤
        mean (literalFieldOutcome P ψ) (fun o => (y o-
          spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
            (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/(2^r : ℕ)) 1 lam)^2) := by
  obtain ⟨ψ,hp,hzero,hsecond⟩ := original_dyadic_bounded_bias_null_mse d r hd hr
    P E F hE hF hsep lam p0 beta hp0 hsmall y hbias
  refine ⟨ψ,hp,hzero,?_⟩
  change _ ≤ mean (literalFieldOutcome P ψ) (fun o => (y o-originalPeriodicLoss d (2^r) lam ψ)^2)
  rw [hzero]
  simpa only [second, sub_zero] using hsecond

/-- The strict consumer retains exact unbiasedness for every original promised input and positive lambda, and obtains the genuine original S²/24 variance floor. -/
theorem unbiased_full_original_null_variance {O K : Type*} [Fintype O] [Fintype K]
    (d r : ℕ) (hd : d=2 ∨ d=3) (hr : 2 ≤ r)
    (P : POVM O (((Fin d → Fin (2^r)) × Fin 2) × ((Fin d → Fin (2^r)) × Fin 2)))
    (E F : O → K → HermitianMat ((Fin d → Fin (2^r)) × Fin 2) ℂ)
    (hE : ∀ o k, 0 ≤ E o k) (hF : ∀ o k, 0 ≤ F o k)
    (hsep : ∀ o, P.mats o = ∑ k, E o k ⊗ₖ F o k)
    (lam p0 : ℝ) (hlam : 0 < lam)
    (hp0 : (Real.sin (2*Real.pi/(2^r : ℕ)))^2/2 ≤ p0)
    (y : O → ℝ)
    (hunbiased : ∀ ψ : (Fin d → Fin (2^r)) → Bool → ℂ,
      OriginalPeriodicPromise d (2^r) p0 ψ → mean (literalFieldOutcome P ψ) y=
        spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
          (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/(2^r : ℕ)) 1 lam) :
    ∃ ψ : (Fin d → Fin (2^r)) → Bool → ℂ,
      OriginalPeriodicPromise d (2^r) p0 ψ ∧
      spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
        (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/(2^r : ℕ)) 1 lam = 0 ∧
      (lam^2*(Real.sin (2*Real.pi/(2^r : ℕ)))^2/(2*Real.pi/(2^r : ℕ))^2)^2/24 ≤
        variance (literalFieldOutcome P ψ) y :=
  original_dyadic_unbiased_null_variance d r hd hr P E F hE hF hsep lam p0 hlam hp0 y hunbiased

end QatlibTests.SCWFNullRisk
