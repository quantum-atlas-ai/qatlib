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
# Affine transformations of the two lowest energy levels

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v f g ψ : V → ℝ} {a b c E F s t : ℝ}


/-- The form of a scaled and shifted Hamiltonian. -/
theorem affine_form_eq (h : A = c • B + a • (1 : Matrix V V ℝ)) (x : V → ℝ) : qform A x = c*qform B x + a*(x ⬝ᵥ x) := by
  rw [h,qform,qform,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
    dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]

/-- A nonnegative affine energy transformation preserves the lowest position. -/
theorem low_affine [Nonempty V] (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : 0 ≤ c) (h : ∀ x, qform A x = c*qform B x + a*(x ⬝ᵥ x)) :
    low ha = c*low hb+a := by
  have h1 := trial ha (ground hb)
  rw [h,qform_of_eigenvector _ _ _ (ground_eq hb),ground_unit,mul_one,mul_one,mul_one] at h1
  have h2 := h (ground ha)
  rw [qform_of_eigenvector _ _ _ (ground_eq ha),ground_unit,mul_one,mul_one] at h2
  have e := trial hb (ground ha)
  rw [ground_unit,mul_one] at e
  exact le_antisymm h1 (by linarith [mul_le_mul_of_nonneg_left e hc])

/-- Testing the lowest plane against a forbidden direction gives the forward bound. -/
theorem push_second [Nontrivial V] (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : 0 ≤ c) (h : ∀ x, qform A x = c*qform B x + a*(x ⬝ᵥ x)) :
    second ha ≤ c*second hb+a := by
  obtain ⟨u,hu,hm,hb'⟩ := plane_trial hb (ground ha)
  have hp := penalty ha u
  rw [dotProduct_comm] at hu
  rw [hu,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,h] at hp
  apply le_of_mul_le_mul_right _ hm
  linarith [mul_le_mul_of_nonneg_left hb' hc]

/-- The ordered separation scales exactly, including zero splitting. -/
theorem gap_affine [Nontrivial V] (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : 0 ≤ c) (h : ∀ x, qform A x = c*qform B x + a*(x ⬝ᵥ x)) :
    second ha-low ha = c*(second hb-low hb) := by
  obtain ⟨u,hu,hm,ha'⟩ := plane_trial ha (ground hb)
  have hp := penalty hb u
  rw [dotProduct_comm] at hu
  rw [hu,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hp
  rw [h] at ha'
  have lo : c*second hb+a ≤ second ha := by
    apply le_of_mul_le_mul_right _ hm
    linarith [mul_le_mul_of_nonneg_left hp hc]
  rw [low_affine ha hb hc h,le_antisymm (push_second ha hb hc h) lo]
  ring

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
