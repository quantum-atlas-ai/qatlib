/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.PhysicalUpper

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators
namespace QatlibTests.SCWFOriginalPhysicalUpper
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.PhysicalUpper

/-- The actual upper endpoint chooses one public finite schedule and states the literal full original loss probability bound uniformly over all promised fields at every real confidence. -/
theorem full_original_real_confidence_upper (D r : ℕ) (hD0 : 0<D) (hD3 : D≤3) (hsize : 256≤(2^r : ℕ))
    (δ : ℝ) (hδ : 0<δ) (hmax : δ≤1/10) :
    ∃ (q : ℚ) (p : LowSpinPlanQ),
      (0<q ∧ (q : ℝ)≤δ ∧ p=physicalPlan D (2^r) (2^(D*r)) ((2^((D*r+1)/2) : ℕ) : ℚ) q) ∧
      (p.copies : ℝ)≤1073741824*((((2^r : ℕ) : ℝ)^2)*Real.log (1/δ)+
        ((2^r : ℕ) : ℝ)*Real.sqrt ((2^(D*r) : ℕ)*Real.log (1/δ))) ∧
      ∀ (a b c k : (Fin D → Fin (2^r)) → ℝ) (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1),
        (∀ j,bellMean a b c k (periodicDoubleShift D (2^r) j)≤256/((2^r : ℕ) : ℝ)^2) →
        finiteBadMass (nativeLowSpinLaw D r p a b c k hz)
          (fun z => (lowSpinOutputQ p (fun _ _ => 0) (periodicDoubleShift D (2^r))
            (((2^r : ℕ) : ℚ)/6) 1 0 (81*((2^r : ℕ) : ℚ)^4/6400) z : ℝ))
          (spinorDiscreteLoss a b c k (fun _ _ => 0) (periodicUnitShift D (2^r))
            (2*Real.pi/((2^r : ℕ) : ℝ)) 1 (2^r)) (((2^r : ℕ) : ℝ)^2)≤δ :=
  original_full_high_confidence_upper D r hD0 hD3 hsize δ hδ hmax

/-- The rate charges the same returned complete native execution receipt rather than an unrelated schedule or an expected-budget surrogate. -/
theorem same_execution_copy_rate {S : Type} [Fintype S] [Nonempty S] [DecidableEq S] [LinearOrder S]
    (D N : ℕ) (hD0 : 0<D) (hD3 : D≤3) (hN : 256≤N) (rootM δ : ℚ) (hδ : 0<δ) (hmax : δ≤1/10)
    (e : Fin D → Equiv.Perm S)
    (z : LowSpinData S D e (physicalPlan D N (Fintype.card S) rootM δ)) :
    let p := physicalPlan D N (Fintype.card S) rootM δ
    ((executeLowSpinQ p (fun _ _ => 0) e ((N : ℚ)/6) 1 0 (81*(N : ℚ)^4/6400) z).copies : ℝ)≤
      268435456*((N : ℝ)^2*Real.log (1/(δ : ℝ))+
        (N : ℝ)*Real.sqrt ((Fintype.card S : ℝ)*Real.log (1/(δ : ℝ)))) :=
  physical_executed_copy_rate D N hD0 hD3 hN rootM δ hδ hmax e z

end QatlibTests.SCWFOriginalPhysicalUpper
