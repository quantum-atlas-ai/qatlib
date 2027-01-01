/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.SpinAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The quadratic form in product coordinates

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace ProductState

/-- An expansion in the complete family, with explicit normalization. -/
theorem expand (s : ℝ) (v : Bits n → ℝ) (x : Bits n) :
    (∑ b, wave s b x * (wave s b ⬝ᵥ v)) = scale s ^ n * v x := by
  simp only [dotProduct,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,wave_columns]
  simp

/-- The corresponding bilinear identity. -/
theorem bilinear (s : ℝ) (v u : Bits n → ℝ) :
    (∑ b, (v ⬝ᵥ wave s b) * (wave s b ⬝ᵥ u)) = scale s ^ n * (v ⬝ᵥ u) := by
  change (∑ b, (∑ i, v i * wave s b i) * (wave s b ⬝ᵥ u)) = _
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,expand]
  rw [dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact energy decomposition on the identity path. -/
theorem spectrum (s : ℝ) (v : Bits n → ℝ) :
    (∑ b, label s b * (wave s b ⬝ᵥ v)^2) =
      scale s ^ n * qform (model (Equiv.refl (Bits n)) s) v := by
  rw [qform,← bilinear]
  apply Finset.sum_congr rfl
  intro b _
  have h : (model (Equiv.refl (Bits n)) s).IsHermitian := field_hermitian _ _
  rw [move h,wave_eq,dotProduct_smul,smul_eq_mul,dotProduct_comm v]
  ring

/-- A level bound is needed only on labels occurring in the input. -/
theorem lower (hs : 0 ≤ s) (v : Bits n → ℝ)
    (h : ∀ b, wave s b ⬝ᵥ v ≠ 0 → E ≤ label s b) :
    E * (v ⬝ᵥ v) ≤ qform (model (Equiv.refl (Bits n)) s) v := by
  apply le_of_mul_le_mul_left _ (pow_pos (scale_pos hs) n)
  rw [mul_left_comm,← bilinear,← spectrum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [dotProduct_comm v,← sq]
  by_cases hb : wave s b ⬝ᵥ v = 0
  · simp [hb]
  exact mul_le_mul_of_nonneg_right (h b hb) (sq_nonneg _)

end ProductState

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
