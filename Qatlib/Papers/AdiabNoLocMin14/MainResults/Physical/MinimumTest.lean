/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground-state equality in the Rayleigh principle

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


variable [Nonempty V]

/-- A minimizing vector has zero overlap with every direction of strictly higher energy. -/
theorem no_upper_mass (h : H.IsHermitian) (he : qform H u ≤ low h*(u ⬝ᵥ u)) (i : V) :
    (h.eigenvalues i-low h)*(u ⬝ᵥ mode h i) = 0 := by
  have eq := le_antisymm he (trial h u)
  rw [← mode_energy h,← mode_mass h u,Finset.mul_sum] at eq
  have hzero : ∑ j, (h.eigenvalues j-low h)*(u ⬝ᵥ mode h j)^2 = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib,eq,sub_self]
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (sub_nonneg.mpr (low_le h j)) (sq_nonneg (u ⬝ᵥ mode h j)))).mp
    hzero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hh with h1 | h1
  · exact mul_eq_zero_of_left h1 _
  · exact mul_eq_zero_of_right _ (sq_eq_zero_iff.mp h1)

/-- Equality in the variational principle forces the full eigen-equation. -/
theorem minimizing (h : H.IsHermitian) (he : qform H u ≤ low h*(u ⬝ᵥ u)) :
    H *ᵥ u = low h • u := by
  have hh (i : V) : mode h i ⬝ᵥ (H *ᵥ u - low h • u) = 0 := by
    rw [dotProduct_sub,move h,mode_action,dotProduct_smul,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,dotProduct_comm (mode h i),← sub_mul]
    exact no_upper_mass h he i
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [← mode_sum h]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (hh i) _

omit [Nonempty V] [DecidableEq V] in
/-- Keeping only the magnitude of an amplitude preserves its mass. -/
theorem magnitude_mass (u : V → ℝ) :
    (fun i => |u i|) ⬝ᵥ (fun i => |u i|) = u ⬝ᵥ u := by
  apply Finset.sum_congr rfl
  intro i _
  exact abs_mul_abs_self _

omit [Nonempty V] [DecidableEq V] in
/-- Absolute values can only decrease the form of a real stoquastic matrix. -/
theorem magnitude_form (h : IsStoquastic H) (u : V → ℝ) :
    qform H (fun i => |u i|) ≤ qform H u := by
  simp only [qform,dotProduct,mulVec_apply_eq_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm,mul_left_comm (u i)]
  by_cases hij : i = j
  · subst j
    rw [abs_mul_abs_self]
  rw [← abs_mul]
  exact mul_le_mul_of_nonpos_left (le_abs_self _) (h.2 i j hij)

/-- Every ground state of a real stoquastic matrix gives a nonnegative one. -/
theorem magnitude_ground (h : H.IsHermitian) (hs : IsStoquastic H)
    (hu : H *ᵥ u = low h • u) :
    H *ᵥ (fun i => |u i|) = low h • (fun i => |u i|) := by
  apply minimizing h
  rw [magnitude_mass,← qform_of_eigenvector _ _ _ hu]
  exact magnitude_form hs _

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
