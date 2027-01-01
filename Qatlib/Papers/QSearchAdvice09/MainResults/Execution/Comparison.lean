/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.MinimumFee
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Expense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sharp order of the proposed algorithm for every distribution

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Strategy.Unknown
variable {n : ℕ} {p : Fin n → ℝ}

/-- The introductory two-sum expression, with the threshold equality
included in the low-mass part. -/
def comparison (p : Fin n → ℝ) :=
  (∑ x ∈ univ.filter (fun i => 1/(n:ℝ) < p i), Real.sqrt (p x)) +
  Real.sqrt n * (∑ x ∈ univ.filter (fun i => p i ≤ 1/(n:ℝ)), p x)

theorem comparison_eq (hn : 0 < n) (p : Fin n → ℝ) :
    comparison p = ∑ x, p x * Schedule.scale n (p x) := by
  simp only [Schedule.weighted_scale hn,sum_add_distrib,← mul_sum,comparison,sum_filter]

/-- The charged total dominates the actual number of membership calls. -/
theorem target_lower (hp : IsProbDist n p) (x : Fin n) :
    Schedule.scale n (p x) ≤ 128 * expense n (p x) (algorithm n) := by
  obtain ⟨U,_,hs⟩ := available x hp
  let e := basic n
  rw [sum_bill e x U hp hs,count_eq e x U x hp hs]
  refine (Schedule.budget_scale (Fin.pos x) (hp.1 x) (point hp x) (rotations n)).trans ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg (nonneg _ _ _ _ _ _) (nonneg _ _ _ _ _ _))) (by norm_num)

theorem target_upper (hp : IsProbDist n p) (x : Fin n) :
    expense n (p x) (algorithm n) ≤ 253 * Schedule.scale n (p x) := by
  obtain ⟨_,hu,hc⟩ := individual hp x
  have h := (Schedule.scales (Fin.pos x) (hp.1 x) (point hp x)).1
  unfold Schedule.scale at h ⊢
  split at h
  · next he =>
    rw [ite_eq_left he]
    have hp' := (show 0 < 1/(n:ℝ) by have := Fin.pos x;positivity).trans he
    have ha := (hc hp').trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    simp only [div_eq_mul_inv] at ha h ⊢
    linarith only [ha,h]
  · next he =>
    rw [ite_eq_right he]
    linarith only [hu,h]

/-- Section 1.1 in both directions. This is the order of the expense
of the proposed algorithm, with no assertion of unknown-model optimality. -/
theorem two_sided (hn : 0 < n) (hp : IsProbDist n p) :
    1 ≤ comparison p ∧ comparison p ≤ 128 * total p ∧ total p ≤ 253 * comparison p := by
  rw [comparison_eq hn]
  unfold total
  constructor
  · rw [← hp.2]
    exact sum_le_sum fun x _ => le_mul_of_one_le_right (hp.1 x)
      (Schedule.scales hn (hp.1 x) (point hp x)).1
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (target_lower hp x) (hp.1 x)
  · rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (target_upper hp x) (hp.1 x)

end Strategy.Unknown

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
