/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full Rayleigh bound and the penalty for the orthogonal component

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


omit [DecidableEq V] in
/-- Norm in raw amplitude coordinates. -/
theorem sq_mass (x : V → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

omit [DecidableEq V] in
/-- Nonzero amplitudes give a positive denominator. -/
theorem mass_pos (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  (sq_mass x).lt_of_ne fun e => hx (dotProduct_self_eq_zero.mp e.symm)

variable [Nonempty V]

/-- Unit normalization in the computational basis. -/
theorem ground_unit (h : H.IsHermitian) : ground h ⬝ᵥ ground h = 1 := by
  simp only [ground,mode_inner,↓reduceIte]

/-- The chosen normalized vector solves the ground-state equation. -/
theorem ground_eq (h : H.IsHermitian) :
    H *ᵥ ground h = low h • ground h := mode_action _ _

/-- No trial vector has energy below the ground level. -/
theorem trial (h : H.IsHermitian) (x : V → ℝ) :
    low h * (x ⬝ᵥ x) ≤ qform H x := by
  rw [← mode_energy h,← mode_mass h x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (low_le h i) (sq_nonneg _)

/-- Keeping a single exceptional ground direction gives a sharper estimate. -/
theorem penalty (h : H.IsHermitian) (x : V → ℝ) :
    second h * (x ⬝ᵥ x) ≤ qform H x + (second h-low h)*(x ⬝ᵥ ground h)^2 := by
  let D := (second h-low h)*(x ⬝ᵥ ground h)^2
  have hh (i : V) : second h * (x ⬝ᵥ mode h i)^2 ≤ h.eigenvalues i * (x ⬝ᵥ mode h i)^2 +
      if i = bottomIndex V then D else 0 := by
    split
    · rename_i he
      subst i
      unfold D ground low
      exact le_of_eq (by ring)
    · rename_i hi
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (second_le h i hi) (sq_nonneg _)
  have e := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [← Finset.mul_sum,mode_mass,Finset.sum_add_distrib,mode_energy] at e
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] using e

/-- Compatibility with the existing variational interface of Theorem 4. -/
theorem low_is_lowest (h : H.IsHermitian) : IsLowestEigenvalue H (low h) := by
  have hg : ground h ≠ 0 := by
    intro e
    simpa [e] using ground_unit h
  refine ⟨⟨ground h,hg,ground_eq h⟩, fun a v hv ha => ?_⟩
  have t := trial h v
  rw [qform_of_eigenvector H v a ha] at t
  exact le_of_mul_le_mul_right t (mass_pos hv)

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
