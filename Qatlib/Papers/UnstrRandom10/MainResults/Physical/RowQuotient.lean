/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Minmax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A form bound for vectors vanishing at a chosen site

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


/-- The ground transform supplies a full quadratic-form inequality for
the diagonal of row quotients. -/
theorem row_form (h : IsStoquastic H) (hu : ∀ i, 0 < u i) (v : V → ℝ) :
    (∑ i, v i * (((H *ᵥ u) i/u i) * v i)) ≤ qform H v := by
  let d (i : V) := (H *ᵥ u) i/u i
  have hs : IsStoquastic (H - diagonal d) := by
    constructor
    · intro i j
      by_cases hij : i = j
      · subst j
        rfl
      simp only [Matrix.sub_apply,diagonal_apply,hij,Ne.symm hij,↓reduceIte,sub_zero]
      exact h.1 i j
    · intro i j hij
      simpa only [Matrix.sub_apply,diagonal_apply,hij,↓reduceIte,sub_zero] using! h.2 i j hij
  have hv : (H - diagonal d) *ᵥ u = 0 := by
    funext i
    rw [sub_mulVec,Pi.sub_apply,Pi.zero_apply,mulVec_diagonal]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hu i).ne').symm
  have hp := posSemidef_of_stoquastic_kernel _ hs u hu hv
  have hq : 0 ≤ qform (H-diagonal d) v := by
    simpa only [qform,star_trivial] using hp.dotProduct_mulVec_nonneg v
  rw [qform_sub_diagonal] at hq
  exact sub_nonneg.mp hq

/-- No bound on the row at the removed site is required. -/
theorem omit_row (h : IsStoquastic H) (hu : ∀ i, 0 < u i) (i : V)
    (he : ∀ j, j ≠ i → E * u j ≤ (H *ᵥ u) j)
    (hv : v i = 0) : E*(v ⬝ᵥ v) ≤ qform H v := by
  refine le_trans ?_ (row_form h hu v)
  rw [dotProduct,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j = i
  · simp [hj,hv]
  have hh := (le_div_iff₀ (hu j)).mpr (he j hj)
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (v j))]

/-- A convenient version for positive extensions of the comparison vector. -/
theorem second_test [Nontrivial V] (hh : H.IsHermitian) (h : IsStoquastic H)
    (hu : ∀ i, 0 < u i) (i : V) (he : ∀ j, j ≠ i → E*u j ≤ (H *ᵥ u) j) :
    E ≤ second hh :=
  second_site hh i fun _ hv => omit_row h hu i he hv

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
