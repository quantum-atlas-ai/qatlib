/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Contraction across a high weight

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles



/-- The lower shift acts on the preceding weight. -/
theorem backward (v : Fin (n+1) → ℝ) (i : Fin n) :
    ((upper n)ᵀ *ᵥ v) i.succ = 1/2*edge n i.val*v i.castSucc := by
  unfold mulVec dotProduct
  rw [sum_eq_single_of_mem i.castSucc (mem_univ _)]
  · simp [upper]
  intro j _ hj
  have h : j.val+1 ≠ i.succ.val := fun he => hj (Fin.ext (by simpa using he))
  simp only [transpose_apply,upper,of_apply,ite_eq_right h,zero_mul]

/-- Each adjacent edge contributes at most n times the neighbouring amplitude
to the doubled spin action. -/
theorem row_bound (i : Fin (n+1)) (hc : 0 ≤ C)
    (hv : ∀ j : Fin (n+1), i.val+1=j.val ∨ j.val+1=i.val → |v j| ≤ C) :
    |2*(spinSx n *ᵥ v) i| ≤ 2*n*C := by
  have h (w : ℕ) (hw : w < n) (j : Fin (n+1)) (hj : |v j| ≤ C) :
      |1/2*edge n w*v j| ≤ 1/2*n*C := by
    have hh := (edge_range hw).2
    have h₁ := zero_le_one.trans (edge_range hw).1
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/2*edge n w)]
    gcongr
  have h₀ : |(upper n *ᵥ v) i| ≤ 1/2*n*C := by
    rw [upper_apply]
    split
    · exact h _ (by assumption) _ (hv _ (Or.inl rfl))
    · rw [abs_zero];positivity
  have h₁ : |((upper n)ᵀ *ᵥ v) i| ≤ 1/2*n*C := by
    cases i using Fin.cases with
    | zero =>
      have he : ((upper n)ᵀ *ᵥ v) 0 = 0 := by simp [mulVec,dotProduct,upper]
      rw [he,abs_zero]
      positivity
    | succ j =>
      rw [backward]
      exact h _ j.isLt _ (hv _ (Or.inr rfl))
  rw [spin_split,add_mulVec,Pi.add_apply,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h₀,h₁,abs_add_le ((upper n *ᵥ v) i) (((upper n)ᵀ *ᵥ v) i)]

/-- At a high site of a nonpositive-energy mode, the incident field
divided by n bounds the fraction of the neighbouring maximum. -/
theorem contract (hn : 0 < n) (ht : 0 ≤ t) (hr : 2*t ≤ n*r)
    (he : chain n t *ᵥ v = E • v) (he' : E ≤ 0)
    (i : Fin (n+1)) (hi : i.val ≠ 0) (hj : i.val ≠ notch n) (hc : 0 ≤ C)
    (hv : ∀ j : Fin (n+1), i.val+1=j.val ∨ j.val+1=i.val → |v j| ≤ C) :
    |v i| ≤ r*C := by
  have hp : (n:ℝ)^2 ≤ cost n i.val-E := by linarith [floor_cost hi hj]
  have hq := (sq_nonneg _).trans hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2)
  calc
    _ ≤ (cost n i.val-E)*|v i| := mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    _ = t*|2*(spinSx n *ᵥ v) i| := by
      rw [← abs_of_nonneg hq,← abs_mul,coordinate he,abs_mul,abs_of_nonneg ht]
    _ ≤ t*(2*n*C) := mul_le_mul_of_nonneg_left (row_bound i hc hv) ht
    _ ≤ _ := by
      have hu := mul_le_mul_of_nonneg_right hr (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc)
      linarith only [hu]

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
