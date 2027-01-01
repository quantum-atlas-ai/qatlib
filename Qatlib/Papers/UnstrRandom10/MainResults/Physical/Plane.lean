/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The span of the two lowest eigenvectors

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


variable [Nontrivial V]

/-- An orthogonal unit vector at the next level. -/
def excited (h : H.IsHermitian) := mode h (nextIndex V)

/-- Eigenvalue equation on the second vector, allowing equal energies. -/
theorem excited_eq (h : H.IsHermitian) :
    H *ᵥ excited h = second h • excited h := mode_action _ _

/-- The excited vector is normalized. -/
theorem excited_unit (h : H.IsHermitian) : excited h ⬝ᵥ excited h = 1 := by
  simp only [excited,mode_inner,↓reduceIte]

/-- The two chosen vectors are orthogonal. -/
theorem excited_ground (h : H.IsHermitian) : excited h ⬝ᵥ ground h = 0 := by
  simp only [excited,ground,mode_inner,next_ne_bottom,↓reduceIte]

/-- Orthogonality with the other ordering. -/
theorem ground_excited (h : H.IsHermitian) : ground h ⬝ᵥ excited h = 0 := by
  rw [dotProduct_comm,excited_ground]

/-- The quadratic form restricted to the first two modes. -/
theorem plane (h : H.IsHermitian) (a b : ℝ) :
    let v := a • ground h + b • excited h
    v ⬝ᵥ v = a^2+b^2 ∧ qform H v = low h*a^2+second h*b^2 := by
  simp only [qform,mulVec_add,mulVec_smul,ground_eq,excited_eq,dotProduct_add,
    add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,ground_unit,excited_unit,
    excited_ground,ground_excited]
  constructor <;> ring

/-- Any single orthogonality constraint leaves a nonzero trial vector
in this plane, of Rayleigh quotient at most the second level. -/
theorem plane_trial (h : H.IsHermitian) (x : V → ℝ) :
    ∃ v : V → ℝ, x ⬝ᵥ v = 0 ∧ 0 < v ⬝ᵥ v ∧ qform H v ≤ second h * (v ⬝ᵥ v) := by
  have hle : low h ≤ second h := low_le h _
  by_cases hg : x ⬝ᵥ ground h = 0
  · refine ⟨ground h,hg,by rw [ground_unit]; exact one_pos,?_⟩
    rw [qform_of_eigenvector _ _ _ (ground_eq h),ground_unit,mul_one,mul_one]
    exact hle
  let a := -(x ⬝ᵥ excited h)
  let b := x ⬝ᵥ ground h
  have hb : 0 < b^2 := sq_pos_of_ne_zero hg
  obtain ⟨hn,he⟩ := plane h a b
  refine ⟨a • ground h + b • excited h,?_,?_,?_⟩
  · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    unfold a b
    ring
  · rw [hn]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) hb
  · rw [he,hn,mul_add]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hle (sq_nonneg a)) _

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
