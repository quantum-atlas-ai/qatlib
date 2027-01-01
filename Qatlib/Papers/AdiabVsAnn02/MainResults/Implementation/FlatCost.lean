/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatShape
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An integer cost with an exceptional low weight

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Filter Set
open scoped Topology ContDiff
variable {n m k j w : ℕ} {s t x y z : ℝ}

namespace Profiles



/-- All coordinates to the left of the notch have small leading potential. -/
theorem small (hw : w ≤ notch n) : (n:ℝ)*shape (w/n) ≤ 1 := by
  by_cases h : notch n = 0
  · have e : w = 0 := by omega
    simp [e,root]
  obtain ⟨k,rfl⟩ := selected h
  rw [notch_at] at hw
  have h₁ : (w:ℝ) / width k ≤ ((k:ℝ)+2)⁻¹ := by
    rw [← fraction]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity)
  have h₂ := flat (by positivity) (by positivity) h₁
  rw [inv_pow,inv_inv] at h₂
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (width k:ℝ))).trans ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  exact size_exp k

/-- The nonexceptional cost rounds upward and includes a quadratic penalty. -/
def high (n w : ℕ) : ℕ := n^2+⌈(n:ℝ)^3*shape (w/n)⌉₊

/-- The unique minimum is at zero. A second low site has integer cost one. -/
def height (n w : ℕ) : ℕ :=
  if w = 0 then 0 else if w = notch n then 1 else high n w

/-- Diagonal entries of the problem Hamiltonian. -/
def cost (n w : ℕ) : ℝ := height n w

/-- The left endpoint costs zero at every size. -/
theorem cost_zero (n : ℕ) : cost n 0 = 0 := by simp [cost,height]

/-- On the selected sizes the positive well has height one. -/
theorem cost_one (k : ℕ) : cost (width k) (point k) = 1 := by
  have h : point k ≠ 0 := by have := range k;omega
  simp [cost,height,notch_at,h]

/-- Everywhere else the quadratic floor is enforced. -/
theorem floor_cost (h : w ≠ 0) (he : w ≠ notch n) :
    (n:ℝ)^2 ≤ cost n w := by
  simp only [cost,height,ite_eq_right h,ite_eq_right he,high,Nat.cast_add,Nat.cast_pow]
  exact le_add_of_nonneg_right (by positivity)

/-- Strict optimality of the zero weight, including unselected sizes. -/
theorem optimum (hn : 1 ≤ n) (hw : 0 < w) : 1 ≤ cost n w := by
  by_cases he : w = notch n
  · simp [cost,height,he,show notch n ≠ 0 by omega]
  exact (one_le_pow₀ (by exact_mod_cast hn : 1 ≤ (n:ℝ))).trans (floor_cost hw.ne' he)

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
