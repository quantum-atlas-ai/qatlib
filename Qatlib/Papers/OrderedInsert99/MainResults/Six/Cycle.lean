/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Correlation and convolution on the doubled six-position register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}



abbrev Z := Fin 12
abbrev Column := Z → ℝ

/-- Correlation at a cyclic offset. -/
def corr (a b : Column) (t : Z) : ℝ := ∑ i, a i * b (i+t)

/-- Applying a real circulant matrix with first column a. -/
def action (a x : Column) (t : Z) : ℝ := ∑ i, a (t-i) * x i

/-- Difference of adjacent coefficients. -/
def diff (x : Column) : Column := fun i => x i - x (i-1)

theorem symmetric (a b : Column) (t : Z) : corr a b t = corr b a (-t) := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
  intro i
  change a i * b (i+t) = b (i+t)*a (i+t+ -t)
  rw [add_neg_cancel_right, mul_comm]

theorem diff_second (a b : Column) (t : Z) :
    corr a (diff b) t = corr a b t - corr a b (t-1) := by
  simp [corr, diff, mul_sub, sum_sub_distrib, add_sub_assoc]

theorem diff_first (a b : Column) (t : Z) :
    corr (diff a) b t = corr a b t - corr a b (t+1) := by
  rw [symmetric, diff_second, ← symmetric, symmetric b a (-t-1)]
  simp [add_comm]

theorem diff_both (x : Column) (t : Z) :
    corr (diff x) (diff x) t = 2*corr x x t - corr x x (t-1) - corr x x (t+1) := by
  rw [diff_first, diff_second, diff_second, add_sub_cancel_right]
  ring

theorem act_corr (a x : Column) (t : Z) : action a x t = corr (fun i => a (-i)) x t := by
  symm
  unfold action corr
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
  intro i
  change a (-i) * x (i+t) = a (t-(i+t))*x (i+t)
  rw [show t-(i+t) = -i by abel]

theorem swap_diff (a x : Column) (t : Z) : action (diff a) x t = action a (diff x) t := by
  simp only [action, diff, sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (1:Z)) _ _ ?_
  intro i
  change a (t-i-1) * x i = a (t-(i+1))*x (i+1-1)
  rw [add_sub_cancel_right, sub_add_eq_sub_sub]

end Qatlib.Papers.OrderedInsert99.MainResults.Six
