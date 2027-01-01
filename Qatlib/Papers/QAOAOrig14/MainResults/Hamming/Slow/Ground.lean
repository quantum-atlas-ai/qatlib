/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Model

@[expose] public section

/-!
# The uniform input minimizes the starting energy

The driver is a nonnegative multiple of nI−B. The maximal mixer
eigenvalue n becomes the lowest initial eigenvalue, zero.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Adiabatic
open scoped InnerProductSpace
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {n : ℕ}

/-- The two endpoints agree exactly with the designated operators. -/
theorem path_ends (n : ℕ) : path n 0 = start n ∧ path n 1 = finish n :=
  endpoints (start n) (finish n)

/-- The initial product state has eigenvalue zero for the scaled driver. -/
theorem start_eigen (n : ℕ) : start n (uniform (Fin n)) = 0 := by
  simp only [start,_root_.smul_apply,_root_.sub_apply,
    one_apply_eq_self,uniform_eigen,Fintype.card_fin,sub_self,smul_zero]

private theorem scaled_energy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : ℝ) (k : ℕ) (B : E →L[ℂ] E) (v : E) (hv : ‖v‖ = 1) :
    energy ((a:ℂ) • ((k:ℂ) • 1 - B)) v = a * (k - energy B v) := by
  simp only [energy,_root_.smul_apply,_root_.sub_apply,
    one_apply_eq_self,inner_smul_left,inner_sub_left,inner_self_eq_norm_sq_to_K,hv]
  simp

/-- No normalized ket has lower starting energy than the uniform ket. -/
theorem ground (v : Register n) (hv : ‖v‖ = 1) :
    energy (start n) (uniform (Fin n)) ≤ energy (start n) v := by
  have he : energy (op (mixer (Fin n))) (uniform (Fin n)) = n := by
    exact energy_eq uniform_norm (by simpa using uniform_eigen (V := Fin n))
  have h := energy_le (op (mixer (Fin n))) hv
  rw [← uniform_top,he] at h
  rw [start,scaled_energy _ _ _ _ uniform_norm,scaled_energy _ _ _ _ hv,he,sub_self,mul_zero]
  exact mul_nonneg (coefficient_nonneg n) (sub_nonneg.mpr h)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
