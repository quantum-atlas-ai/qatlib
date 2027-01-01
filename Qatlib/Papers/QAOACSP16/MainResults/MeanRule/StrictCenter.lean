/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.SlopeVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lone active non-unary clause cannot be trapped by the mean threshold

At a nonzero derivative its sign decision is uniquely determined.
The one-label response therefore dominates the cross moment, with
no condition on the sign chosen if the derivative itself is zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open PredicateFour.CSPModel PredicateFour.Typicality Greedy Bonami

variable {V : Type} [Fintype V] [DecidableEq V]
variable (Q : Predicate V) (j : V)

/-- The uncentered second moment includes the squared threshold. -/
theorem second_identity :
    moment (deviation Q j) 2 + center Q j ^ 2 = moment (slope Q j) 2 := by
  have he (x : V → Bool) : slope Q j x ^ 2 =
      slope Q j x * deviation Q j x + center Q j * slope Q j x := by
    unfold deviation
    ring
  rw [← cross,show moment (slope Q j) 2 = uniformExpect (fun x => slope Q j x ^ 2) from rfl,
    funext he,uniformExpect_add,uniformExpect_smul,center,sq]

variable (hb : ∀ x, Q.val x = 0 ∨ Q.val x = 1) (hj : j ∈ Q.scope)
variable (h₂ : 2 ≤ Q.scope.card) (ht : Walsh.coeff Q.val Q.scope ≠ 0)
include hb hj h₂ ht

/-- Positive frozen variance forces a strictly interior mean. -/
theorem strict : -1/2 < center Q j ∧ center Q j < 1/2 := by
  have hp := (sq_pos_of_ne_zero ht).trans_le (top_bound Q j hj h₂)
  have hu : moment (slope Q j) 2 ≤ 1/4 := by
    refine (Entropy.mono (g := fun _ => 1/4) ?_).trans_eq (uniformExpect_const _)
    intro x
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (half Q j hb x) 2).trans_eq (by norm_num)
  have hh : center Q j ^ 2 < (1/2:ℝ)^2 := by linarith only [hu,hp,second_identity Q j]
  have ha := abs_lt.mp (by simpa using (sq_lt_sq.mp hh) : |center Q j| < 1/2)
  simpa only [neg_div] using ha

/-- For one active table the printed sign has at least the cross-moment gain. -/
theorem single (x : V → Bool) (b : Bool) :
    slope Q j x * deviation Q j x ≤ slope Q j x * Smooth.sign b (deviation Q j x) := by
  obtain ⟨hl,hu⟩ := strict Q j hb hj h₂ ht
  have ha := abs_le.mp (bounded Q j hb x)
  rcases values Q j hb x with h|h|h
  · have hd : deviation Q j x < 0 := by unfold deviation;linarith only [h,hl]
    rw [h,show Smooth.sign b (deviation Q j x) = -1 by
      simp [Smooth.sign,Centered.choose,hd,not_lt.mpr hd.le]]
    linarith only [ha.1]
  · simp [h]
  · have hd : 0 < deviation Q j x := by unfold deviation;linarith only [h,hu]
    rw [h,show Smooth.sign b (deviation Q j x) = 1 by simp [Smooth.sign,Centered.choose,hd]]
    linarith only [ha.2]

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
