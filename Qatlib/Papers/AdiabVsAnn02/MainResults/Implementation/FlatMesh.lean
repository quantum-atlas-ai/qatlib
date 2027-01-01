/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TiePotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A dyadic sequence with a long shrinking interval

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



/-- The number of edges from either low point to the central cut, up to one. -/
def span (k : ℕ) := 2^(k^2)

/-- The second low weight. -/
def point (k : ℕ) := 2*span k

/-- Register size on the selected sequence. -/
def width (k : ℕ) := (k+2)*point k

/-- The exceptional weight lies in the physical range. -/
theorem range (k : ℕ) : 0 < span k ∧ 2 ≤ point k ∧ 2*point k ≤ width k := by
  have h : 0 < span k := by unfold span; positivity
  rw [width,point]
  constructor
  · exact h
  constructor
  · omega
  exact Nat.mul_le_mul_right _ (by omega)

/-- Strict increase permits the costs at selected sizes to be extended to all sizes. -/
theorem increasing : StrictMono width := by
  intro i j h
  unfold width point span
  have he : i^2 ≤ j^2 := Nat.pow_le_pow_left h.le _
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right h 2) (by positivity))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)))

/-- The dyadic sequence escapes every finite size bound. -/
theorem unbounded : Tendsto width atTop atTop := increasing.tendsto_atTop

/-- At unselected sizes the bump disappears into the zero weight. -/
def notch := Function.extend width point (fun _ => 0)

/-- The specified weight is recovered exactly. -/
theorem notch_at (k : ℕ) : notch (width k) = point k :=
  increasing.injective.extend_apply _ _ k

/-- A nonzero exceptional weight must be on the chosen sequence. -/
theorem selected (hn : notch n ≠ 0) : ∃ k, width k = n := by
  by_contra h
  exact hn (Function.extend_apply' point (fun _ => 0) n h)

/-- Size comparison giving a small positive upper bound for the flat profile. -/
theorem size_exp (k : ℕ) : (width k:ℝ) ≤ exp (((k:ℝ)+2)^2) := by
  have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have h₁ : (k:ℝ)+2 ≤ exp (k+1) := by linarith [add_one_le_exp ((k:ℝ)+1)]
  have h₂ : (2:ℝ)^(k^2) ≤ exp ((k:ℝ)^2) := by
    have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h (k^2)
    rw [← Real.exp_nat_mul] at h₃
    simpa using h₃
  unfold width point span
  push_cast
  apply (mul_le_mul h₁ (mul_le_mul h h₂ (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  nlinarith [(show (0:ℝ) ≤ k from by positivity)]

/-- Fraction of the bits at the second low point. -/
theorem fraction (k : ℕ) : (point k:ℝ)/width k = ((k:ℝ)+2)⁻¹ := by
  have hp : 0 < (point k:ℝ) := by exact_mod_cast (show 0 < point k by have := range k;omega)
  unfold width
  push_cast
  field_simp

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
