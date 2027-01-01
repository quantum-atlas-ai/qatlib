/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.FormRange
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Minmax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Changing the interpolation parameter and tracking both levels

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- Affine dependence for every test state, with no normalization needed. -/
theorem affine_form (c u : Bits n → ℝ) (s : ℝ) :
    qform (field c s) u = (1-s)*qform (kinetic n) u + s*qform (diagonal c) u := by
  simp only [qform,field,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]

/-- One-sided perturbation estimate for the two quadratic forms. -/
theorem compare_form (hc : InRange c) (s t : ℝ) (u : Bits n → ℝ) :
    qform (field c s) u ≤ qform (field c t) u + (n*|s-t|)*(u ⬝ᵥ u) := by
  obtain ⟨hk,hK⟩ := kinetic_bound u
  obtain ⟨hd,hD⟩ := diagonal_bound hc u
  have h : |qform (diagonal c) u - qform (kinetic n) u| ≤ (n:ℝ)*(u ⬝ᵥ u) := by
    rw [abs_le]
    constructor <;> linarith
  have e := mul_le_mul_of_nonneg_left h (abs_nonneg (s-t))
  rw [← abs_mul] at e
  rw [affine_form,affine_form]
  linarith [(abs_le.mp e).2]

/-- Ground energy for the matrix with general diagonal. -/
def bottom (c : Bits n → ℝ) (s : ℝ) := low (field_hermitian c s)

/-- Second energy for this matrix, using multiplicities. -/
def upper (c : Bits n → ℝ) (s : ℝ) := second (field_hermitian c s)

/-- Uniform variation bound for the lowest energy. -/
theorem compare_low (hc : InRange c) (s t : ℝ) :
    |bottom c s-bottom c t| ≤ n*|s-t| := by
  have a := low_compare (field_hermitian c s) (field_hermitian c t) _ (compare_form hc s t)
  have b := low_compare (field_hermitian c t) (field_hermitian c s) _ (compare_form hc t s)
  rw [abs_sub_comm t s] at b
  unfold bottom
  rw [abs_le]
  constructor <;> linarith

/-- Uniform variation bound for the next energy, even at a multiple eigenvalue. -/
theorem compare_upper [NeZero n] (hc : InRange c) (s t : ℝ) :
    |upper c s-upper c t| ≤ n*|s-t| := by
  have a := second_compare (field_hermitian c s) (field_hermitian c t) _ (compare_form hc s t)
  have b := second_compare (field_hermitian c t) (field_hermitian c s) _ (compare_form hc t s)
  rw [abs_sub_comm t s] at b
  unfold upper
  rw [abs_le]
  constructor <;> linarith

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
