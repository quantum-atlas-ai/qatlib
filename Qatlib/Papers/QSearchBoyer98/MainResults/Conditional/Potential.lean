/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Cross
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summing the bias correction over the earlier geometric windows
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

private def primitive (s x : ℝ) :=
  2.5*x + 3*x*s^2 - x^3/(12*(1.2^3-1)) - 0.0035*x^5/(1.2^5-1)

private theorem difference (s x : ℝ) :
    primitive s (1.2*x) - primitive s x = x/2 - gain x + 0.6*x*s^2 := by
  unfold primitive gain
  norm_num
  ring

private theorem start_bound {s : ℝ} (hp : 0 ≤ s) (hu : s ≤ 1) :
    2.5*s ≤ primitive s s := by
  unfold primitive
  norm_num
  linarith only [pow_nonneg hp 3,pow_le_pow_of_le_one hp hu (by decide : 3 ≤ 5)]

private theorem end_bound {s : ℝ} (hp : 0 ≤ s) (hs : s ≤ 0.41)
    (hl : 1 ≤ r) (hu : r ≤ 1.2) :
    primitive s r ≤ 2.7964-1.9*(1.2-r)+1.5*s := by
  have hr : 0 < r := by linarith
  have h₃ : 1.2^3 - 3*1.2^2*(1.2-r) ≤ r^3 := by
    linarith only [show 0 ≤ (r-1.2)^2*(r+2.4) by positivity]
  have h₅ : 1.2^5 - 5*1.2^4*(1.2-r) ≤ r^5 := by
    have h : 0 ≤ (r-1.2)^2*(r^3+2*1.2*r^2+3*1.2^2*r+4*1.2^3) := by positivity
    linarith only [h]
  have h₂ := mul_le_mul_of_nonneg_right hu (sq_nonneg s)
  unfold primitive
  norm_num
  linarith only [hp,hu,h₃,h₅,h₂,mul_le_mul_of_nonneg_right hs hp]

/-- Conditional prefix bound in the sparse regime. The dependence on
where the real crossing occurred is kept for the subsequent attempts. -/
theorem past_sparse {L : ℕ} (h : Crossing p L) (hs : scale p ≤ 0.41) :
    past p L ≤ 2.7964-1.9*(1.2-nominal p L)-scale p := by
  let f := fun j => primitive (scale p) (nominal p j)
  have he : past p L ≤ ∑ i ∈ Finset.range L, (f (i+1)-f i) := by
    apply Finset.sum_le_sum
    intro i hi
    unfold f
    rw [nominal_step,difference]
    exact early_cost hs (nominal_ge p i) (h.2 i (Finset.mem_range.mp hi)).le
  rw [Finset.sum_range_sub] at he
  unfold f at he
  rw [nominal_first] at he
  have hp := (scale_pos p).le
  linarith only [he,start_bound hp (scale_le p),end_bound hp hs h.1 (ceiling h)]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
