/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Squares
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Negative directions and codimension-one complements

Only the first two ordered levels are needed. Two independent
negative pivot coordinates suffice to build a negative direction
in the kernel of any one linear condition.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

open Finset Matrix

variable {n : ℕ} (p : Fin (n+1) → ℝ) (a : Fin n → ℝ)

/-- Every eliminated coordinate is a dot product in the original basis. -/
theorem normal (i : Fin (n+1)) :
    ∃ v : Fin (n+1) → ℝ, ∀ x, v ⬝ᵥ x = eliminate a x i := by
  by_cases h : i.val < n
  · refine ⟨Pi.single i 1 - Pi.single ⟨i.val+1,by omega⟩ (a ⟨i,h⟩),fun x => ?_⟩
    simp [sub_dotProduct,eliminate,h]
  · refine ⟨Pi.single i 1,fun x => ?_⟩
    simp [eliminate,h]

/-- With all but one pivot nonnegative, the form is nonnegative on
an explicit hyperplane. -/
theorem complement (r : Fin (n+1)) (h : ∀ i, i ≠ r → 0 ≤ p i) :
    ∃ v : Fin (n+1) → ℝ, ∀ x, v ⬝ᵥ x = 0 → 0 ≤ diagonal p (eliminate a x) := by
  obtain ⟨v,he⟩ := normal a r
  refine ⟨v,fun x hx => sum_nonneg fun i _ => ?_⟩
  by_cases hi : i = r
  · rw [hi,← he,hx]
    simp
  · exact mul_nonneg (h i hi) (sq_nonneg _)

private theorem one (r : Fin (n+1)) :
    diagonal p (Pi.single r 1) = p r := by
  rw [diagonal,sum_eq_single r]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- A negative pivot supplies an explicit negative direction. -/
theorem one_negative (r : Fin (n+1)) (hr : p r < 0) :
    ∃ x, diagonal p (eliminate a x) < 0 := by
  obtain ⟨x,hx⟩ := (invertible a).2 (Pi.single r 1)
  exact ⟨x,by rwa [hx,one]⟩

/-- Two negative pivots provide such a direction subject to any one
homogeneous linear constraint. -/
theorem two_negative {r s : Fin (n+1)} (hrs : r ≠ s) (hr : p r < 0) (hs : p s < 0)
    (v : Fin (n+1) → ℝ) :
    ∃ x, v ⬝ᵥ x = 0 ∧ diagonal p (eliminate a x) < 0 := by
  obtain ⟨x,hx⟩ := (invertible a).2 (Pi.single r 1)
  obtain ⟨y,hy⟩ := (invertible a).2 (Pi.single s 1)
  by_cases hv : v ⬝ᵥ x = 0
  · exact ⟨x,hv,by rwa [hx,one]⟩
  let z := (v ⬝ᵥ x) • y - (v ⬝ᵥ y) • x
  refine ⟨z,?_,?_⟩
  · simp only [z,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    ring
  · simp only [z,map_sub,map_smul,hx,hy,diagonal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    apply sum_neg'
    · intro i _
      by_cases hi : i = r
      · exact mul_nonpos_of_nonpos_of_nonneg (hi.symm ▸ hr.le) (sq_nonneg _)
      by_cases hj : i = s
      · exact mul_nonpos_of_nonpos_of_nonneg (hj.symm ▸ hs.le) (sq_nonneg _)
      simp [hi,hj]
    · refine ⟨s,mem_univ _,mul_neg_of_neg_of_pos hs (sq_pos_of_ne_zero ?_)⟩
      simpa [hrs.symm] using hv

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
