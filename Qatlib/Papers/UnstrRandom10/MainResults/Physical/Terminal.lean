/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.TrialEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scrambled ground state at the end of the path

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- The full cost is exactly zero only at the scrambled zero word. -/
theorem cost_zero (π : Equiv.Perm (Bits n)) (x : Bits n) :
    cost π x = 0 ↔ x = π (origin n) := by
  simp only [cost,Nat.cast_eq_zero,zero_weight,π.symm_apply_eq]

/-- Every other cost is at least one. -/
theorem cost_ge {x : Bits n} (h : x ≠ π (origin n)) : 1 ≤ cost π x := by
  have hh := mt (cost_zero π x).mp h
  unfold cost at *
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Nat.cast_eq_zero.mpr hh)

/-- At the terminal time the field acts diagonally. -/
theorem terminal_apply (π : Equiv.Perm (Bits n)) (u : Bits n → ℝ) (x : Bits n) :
    (model π 1 *ᵥ u) x = cost π x*u x := by
  simp [model,field_action]

/-- Nonnegative energy throughout the physical parameter interval. -/
theorem energy_nonneg (π : Equiv.Perm (Bits n)) (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ energy π s := by
  rw [energy,← ground_form,affine_form]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (kinetic_bound _).1)
    (mul_nonneg hs.1 (diagonal_bound (cost_range π) _).1)

/-- Initial energy. -/
theorem initial_zero (π : Equiv.Perm (Bits n)) : energy π 0 = 0 :=
  le_antisymm (by simpa using trial_uniform π 0) (energy_nonneg π ⟨le_rfl,zero_le_one⟩)

/-- Terminal energy. -/
theorem terminal_zero (π : Equiv.Perm (Bits n)) : energy π 1 = 0 :=
  le_antisymm (by simpa using trial_minimum π 1) (energy_nonneg π ⟨zero_le_one,le_rfl⟩)

/-- All ground vectors at the terminal time are supported on the unique minimizer. -/
theorem terminal_support (h : model π 1 *ᵥ u = 0)
    {x : Bits n} (hx : x ≠ π (origin n)) : u x = 0 := by
  have hh := congrFun h x
  rw [terminal_apply,Pi.zero_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mt (cost_zero π x).mp hx)

/-- The terminal normalized ground state, up to its sign. -/
theorem terminal_target (π : Equiv.Perm (Bits n)) :
    model π 1 *ᵥ Pi.single (π (origin n)) 1 = 0 := by
  funext x
  rw [terminal_apply]
  by_cases h : x = π (origin n)
  · rw [(cost_zero _ _).mpr h,zero_mul,Pi.zero_apply]
  simp [Pi.single_eq_of_ne h]

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
