/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.PaidSeparation

@[expose] public section


set_option autoImplicit false
open Qatlib.Foundations.QueryWordCore.Circuit
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators ComplexOrder HermitianMat
namespace QatlibTests.SCWFPhysicalNullSeparation
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.SpinorSampling.Retained.PrefixSupply
open Qatlib.Concepts.SpinorSampling.FiniteExecution.MeasuredReset
open Qatlib.Foundations.FiniteStats.BornEstimator
local instance (d N : ℕ) : DecidableEq (Fin d → Fin N) := Classical.decEq _

/-- The actual computed finite plan and its same physical record law give the whole original loss, exact null variance and complete two-copy physical receipts. -/
theorem complete_physical_finite_estimator (d r : ℕ) (lam beta : ℚ)
    (hd : d=2 ∨ d=3) (hr : 2≤r) (hlam : 0<lam) (hbeta : 0<beta) :
    ∃ c,paidPairPlanQ d r lam beta=some c ∧
      (∀ (ψ : PairGrid d r → Bool → ℂ) (hψ : ∀ x,qubitMass (ψ x)=1),
        |(physicalPairLaw d r ψ hψ).expect (fun z => (physicalPairOutputQ d r lam c z : ℝ))-
          spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
            (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/((2^r : ℕ) : ℝ)) 1 (lam : ℝ)|≤(beta : ℝ)) ∧
      (∀ (ψ : PairGrid d r → Bool → ℂ) (hψ : ∀ x,qubitMass (ψ x)=1),
        spinorDiscreteLoss (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ)
          (fun _ _ => 0) (periodicUnitShift d (2^r)) (2*Real.pi/((2^r : ℕ) : ℝ)) 1 (lam : ℝ)=0 →
        (physicalPairLaw d r ψ hψ).expect (fun z => (physicalPairOutputQ d r lam c z : ℝ))=0 ∧
        (physicalPairLaw d r ψ hψ).variance (fun z => (physicalPairOutputQ d r lam c z : ℝ))=
          8*(d : ℝ)*(paidGridSize d r : ℝ)*(c.value : ℝ)^2 ∧
        (physicalPairLaw d r ψ hψ).variance (fun z => (physicalPairOutputQ d r lam c z : ℝ))≤
          32*(d : ℝ)*(paidGridSize d r : ℝ)/(2*Real.pi/((2^r : ℕ) : ℝ))^4) ∧
      (∀ (ψ : PairGrid d r → Bool → ℂ) (hψ : ∀ x,qubitMass (ψ x)=1)
        (z : (Bool × Fin 4) × PhysicalPairObservation d r),
        (physicalPairLaw d r ψ hψ).prob z≠0 →
          ∃ t,physicalPairSelectedTrace d r z=some t ∧ pairTraceBudget d r t) ∧
      (∀ (ψ : PairGrid d r → Bool → ℂ) (hψ : ∀ x,qubitMass (ψ x)=1),
        (physicalPairLaw d r ψ hψ).expect (physicalCaptureFee d r)=3*(d : ℝ)/4 ∧
        (physicalPairLaw d r ψ hψ).expect (physicalTestFee d r)=
          (d : ℝ)/(4*(paidGridSize d r : ℝ))) ∧
      (∀ (ψ : PairGrid d r → Bool → ℂ) (x : PairGrid d r),
        AtMostOnePhysicalSpin (canonicalFirstStorageBoundary d r ψ x)) ∧
      (∀ (n : ℕ) (φ : QState (Reg n)) (out : Reg n),
        AtMostOnePhysicalSpin
          (Run (1 : Matrix (Reg n) (Reg n) ℂ) (measuredClearProgram (allPhysicalWires n) out)
            (ApplyGate (measuredMaskMatrix (allPhysicalWires n) out) φ))) ∧
      c.bits≤2*max 16 (inverseSquareBitsQ (2^r) (paidPairEnvelopeQ d r lam) beta) :=
  Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.physical_pair_estimator_exists d r lam beta hd hr hlam hbeta

/-- In the original explicit public numerical separation regime, every uniformly bounded-bias finite-output PSD-separable two-copy estimator has strictly larger variance than the actual finite-output retained-spin protocol at a legal zero-full-loss input. -/
theorem original_separable_risk_separation {O K : Type*} [Fintype O] [Fintype K]
    (d r : ℕ) (hd : d=2 ∨ d=3) (hr : 2≤r)
    (P : POVM O (((Fin d → Fin (2^r)) × Fin 2) × ((Fin d → Fin (2^r)) × Fin 2)))
    (E F : O → K → HermitianMat ((Fin d → Fin (2^r)) × Fin 2) ℂ)
    (hE : ∀ o k,0≤E o k) (hF : ∀ o k,0≤F o k)
    (hsep : ∀ o,P.mats o=∑ k,E o k ⊗ₖ F o k)
    (lam beta : ℚ) (hlam : 0<lam) (hbeta : 0<beta) (p0 : ℝ)
    (hp0 : (Real.sin (2*Real.pi/(2^r : ℕ)))^2/2≤p0)
    (hseparate : 32*(d : ℝ)*(paidGridSize d r : ℝ)/(2*Real.pi/(2^r : ℕ))^4 <
      ((lam : ℝ)^2*(Real.sin (2*Real.pi/(2^r : ℕ)))^2/(2*Real.pi/(2^r : ℕ))^2-(beta : ℝ))^2/24-
        (beta : ℝ)^2)
    (y : O → ℝ)
    (hbias : ∀ ψ : PairGrid d r → Bool → ℂ,
      OriginalPeriodicPromise d (2^r) p0 ψ →
      |mean (literalFieldOutcome P ψ) y-originalPeriodicLoss d (2^r) (lam : ℝ) ψ|≤(beta : ℝ)) :
    ∃ c,paidPairPlanQ d r lam beta=some c ∧
      ∃ ψ : PairGrid d r → Bool → ℂ, ∃ hp : OriginalPeriodicPromise d (2^r) p0 ψ,
        originalPeriodicLoss d (2^r) (lam : ℝ) ψ=0 ∧
        (physicalPairLaw d r ψ hp.1).variance
          (fun z => (physicalPairOutputQ d r lam c z : ℝ)) < variance (literalFieldOutcome P ψ) y :=
  Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.physical_pair_strict_null_risk_separation d r hd hr P E F hE hF hsep lam beta hlam hbeta p0 hp0 hseparate y hbias

/-- The source's explicit lambda=N² choice also gives a nonempty finite-output beta=1 separation regime on every original d=2 or 3 dyadic N≥256 grid. -/
theorem original_nonempty_regime (d r : ℕ) (hd : d=2 ∨ d=3) (hr : 8≤r) :
    32*(d : ℝ)*(paidGridSize d r : ℝ)/(2*Real.pi/((2^r : ℕ) : ℝ))^4 <
      ((((2^r : ℕ) : ℝ)^4*(Real.sin (2*Real.pi/((2^r : ℕ) : ℝ)))^2/
        (2*Real.pi/((2^r : ℕ) : ℝ))^2)-1)^2/24-1 :=
  Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.physical_pair_explicit_nonempty_regime d r hd hr

/-- The explicit nonempty regime also has a valid original common public promise threshold below one half. -/
theorem original_common_promise (r : ℕ) (hr : 8≤r) :
    (Real.sin (2*Real.pi/((2^r : ℕ) : ℝ)))^2/2≤256/(((2^r : ℕ) : ℝ)^2) ∧
      256/(((2^r : ℕ) : ℝ)^2)≤1/2 :=
  Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.physical_pair_explicit_promise r hr

/-- Explicit original legal parameters give a strict finite-output physical separation against every uniformly bounded-bias full-address PSD-separable two-copy estimator. -/
theorem original_explicit_physical_risk_separation {O K : Type*} [Fintype O] [Fintype K]
    (d r : ℕ) (hd : d=2 ∨ d=3) (hr : 8≤r)
    (P : POVM O (((Fin d → Fin (2^r)) × Fin 2) × ((Fin d → Fin (2^r)) × Fin 2)))
    (E F : O → K → HermitianMat ((Fin d → Fin (2^r)) × Fin 2) ℂ)
    (hE : ∀ o k,0≤E o k) (hF : ∀ o k,0≤F o k)
    (hsep : ∀ o,P.mats o=∑ k,E o k ⊗ₖ F o k) (y : O → ℝ)
    (hbias : ∀ ψ : PairGrid d r → Bool → ℂ,
      OriginalPeriodicPromise d (2^r) (256/(((2^r : ℕ) : ℝ)^2)) ψ →
      |mean (literalFieldOutcome P ψ) y-
        originalPeriodicLoss d (2^r) (((2^r : ℕ) : ℝ)^2) ψ|≤1) :
    256/(((2^r : ℕ) : ℝ)^2)≤1/2 ∧
    ∃ c,paidPairPlanQ d r (((2^r : ℕ) : ℚ)^2) 1=some c ∧
      ∃ ψ : PairGrid d r → Bool → ℂ,
      ∃ hp : OriginalPeriodicPromise d (2^r) (256/(((2^r : ℕ) : ℝ)^2)) ψ,
        originalPeriodicLoss d (2^r) (((2^r : ℕ) : ℝ)^2) ψ=0 ∧
        (physicalPairLaw d r ψ hp.1).variance
          (fun z => (physicalPairOutputQ d r (((2^r : ℕ) : ℚ)^2) c z : ℝ)) <
          variance (literalFieldOutcome P ψ) y :=
  Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.physical_pair_original_explicit_separation
    d r hd hr P E F hE hF hsep y hbias

end QatlibTests.SCWFPhysicalNullSeparation
