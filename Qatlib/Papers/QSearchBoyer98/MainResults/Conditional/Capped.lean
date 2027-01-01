/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Window
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Charges after the real search window has reached its cap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
variable {p : Parameters}

theorem fixed_width (p : Parameters) : advance p p.cap = p.cap := by
  rw [advance,min_eq_right (by linarith [p.capped])]

private theorem stable {b : ℝ} (hb : 0 ≤ b)
    (h : p.cap/2 + miss p p.cap*b ≤ b) (n : ℕ) :
    future p p.cap n ≤ b := by
  have hp : 0 < p.cap := by linarith [p.capped]
  induction n with
  | zero => rw [future];exact hb
  | succ n ih =>
    rw [future,fixed_width]
    exact (add_le_add (charge p hp)
      (mul_le_mul_of_nonneg_left ih (chance p p.capped).1)).trans h

/-- At a cap above three halves a fixed extra allowance covers all
future retries for every possible trigonometric phase. -/
theorem large_cap (hc : 1.5 ≤ p.cap) (n : ℕ) :
    future p p.cap n ≤ p.cap + 0.75 := by
  apply stable (by linarith)
  have hb := (chance p p.capped).2.2
  apply le_of_mul_le_mul_left _ (show 0 < 4*p.cap by linarith)
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ p.cap+0.75 by linarith),hc]

/-- At the two earlier windows where the cap can first intervene, the
doubled phase is in the lower half-circle. -/
theorem low_cap (hs : scale p ≤ 0.41) (hc : p.cap ≤ 2.5) (n : ℕ) :
    future p p.cap n ≤ p.cap := by
  have hl := p.sparse_cap hs
  have hp : 0 < p.cap := by linarith
  apply stable hp.le
  have ha := arc_bounds p hp
  have hu := (arc_error hs p.cap).2
  have hy := bounds p hp
  have hh : sin (2*arc p p.cap) ≤ 0 := by
    rw [← Real.sin_pi_sub]
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
    · linarith [ha.1,Real.pi_lt_d6]
    · linarith [hy.2,Real.pi_gt_d6]
  have hq : miss p p.cap ≤ 1/2 := by
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hh (by linarith [hy.1]))
  linarith only [mul_le_mul_of_nonneg_right hq hp.le]

/-- A ceiling sufficient in all three cap regimes. -/
def CapBudget (X b : ℝ) : Prop :=
  X < 1.9 ∨ (X ≤ 2.5 ∧ X ≤ b) ∨ X+0.75 ≤ b

theorem at_cap {X b : ℝ} (hs : scale p ≤ 0.41) (h : p.cap ≤ X)
    (hb : CapBudget X b) (n : ℕ) : future p p.cap n ≤ b := by
  have hc := p.sparse_cap hs
  rcases hb with h₁|h₂|h₃
  · linarith
  · exact (low_cap hs (h.trans h₂.1) n).trans (h.trans h₂.2)
  · exact (large_cap (p := p) (by linarith) n).trans (by linarith)

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
