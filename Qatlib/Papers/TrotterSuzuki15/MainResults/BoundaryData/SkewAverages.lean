/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Means
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bounded inverse Cayley approximants are commuting skew operators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Cayley
variable {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable {u v w : H₁} {G F : Gate H₁}


/-- The Laurent sum acts pointwise by a finite difference
of sums of vectors. -/
theorem odd_eval (G : Gate H₁) (n : ℕ) (u : H₁) :
    oddSum G n u = ∑ j ∈ Finset.range n, ((linear G.symm^(j+1)) u - (linear G^(j+1)) u) := by
  rw [oddSum,sum_apply]
  rfl

/-- A finite Laurent sum is skew-Hermitian. -/
theorem odd_skew (G : Gate H₁) (n : ℕ) (u v : H₁) :
    inner ℂ u (oddSum G n v) = -inner ℂ (oddSum G n u) v := by
  rw [odd_eval,odd_eval,inner_sum,sum_inner,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sub_left,inner_sub_right,power_pair,power_pair,LinearIsometryEquiv.symm_symm]
  abel

/-- Bounded skew approximants to the inverse Cayley transform. -/
def slope (G : Gate H₁) (n : ℕ) : H₁ →L[ℂ] H₁ :=
  Complex.ofReal ((n:ℝ)⁻¹) • ∑ j ∈ Finset.range n, oddSum G j

/-- The averages are again skew-Hermitian. -/
theorem slope_skew (G : Gate H₁) (n : ℕ) : Skew (slope G n).toLinearMap := by
  intro u v
  change inner ℂ u (slope G n v) = -inner ℂ (slope G n u) v
  rw [slope,smul_apply,smul_apply,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    sum_apply,sum_apply,inner_sum,sum_inner]
  simp only [odd_skew,Finset.sum_neg_distrib,mul_neg]

/-- Any operator commuting with both unitary directions
commutes with the bounded approximants. -/
theorem slope_commutes {A : H₁ →L[ℂ] H₁}
    (hf : Commute A (linear G)) (hb : Commute A (linear G.symm)) (n : ℕ) :
    Commute A (slope G n) :=
  (Commute.sum_right _ (oddSum G) _ fun _ _ => Commute.sum_right _ _ _ fun k _ =>
    (hb.pow_right (k+1)).sub_right (hf.pow_right (k+1))).smul_right _

/-- The bounded approximants commute pairwise. -/
theorem slope_pair (G : Gate H₁) (m n : ℕ) : Commute (slope G m) (slope G n) :=
  slope_commutes (slope_commutes (Commute.refl _) (forward_reverse G) m).symm
    (slope_commutes (forward_reverse G).symm (Commute.refl _) m).symm n

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
