/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Prior
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Minimum
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Optimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From rank moments to classical and quantum program costs

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics

namespace Deterministic
variable {n : ℕ}

/-- Inferring the last label changes the rank sum by at most a factor two
on nontrivial lists. The one-element list costs no queries. -/
theorem multiplicative (hn : 2 ≤ n) {p : Fin n → ℝ} (hp : IsProbDist n p)
    (ho : Antitone p) :
    1 ≤ optimum p ∧ classicalAverageQueries p ≤ 2 * optimum p ∧
    optimum p ≤ classicalAverageQueries p := by
  cases n with
  | zero => omega
  | succ n =>
    rw [optimum_eq hp ho]
    have h : 1 ≤ classicalAverageQueries p - p (Fin.last n) := by
      rw [← saving,← hp.2]
      refine sum_le_sum fun i _ => le_mul_of_one_le_right (hp.1 i) ?_
      have hi : 1 ≤ rankCost i := by unfold rankCost;omega
      change (1:ℝ) ≤ (rankCost i : ℝ)
      exact_mod_cast hi
    have hu : p (Fin.last n) ≤ 1 :=
      (single_le_sum (s := univ) (fun i _ => hp.1 i) (mem_univ _)).trans hp.2.le
    exact ⟨h,by linarith only [h,hu],sub_le_self _ (hp.1 _)⟩

end Deterministic

namespace Prior
variable {k : ℝ} {n : ℕ}

/-- Least expected cost of classical decision trees. -/
def D (k : ℝ) (n : ℕ) := Deterministic.optimum (powerLawProb k n)

/-- Infimum of expected query costs in the adaptive model. -/
def Q (k : ℝ) (n : ℕ) := Strategy.optimum (powerLawProb k n)

theorem classical_bound (hk : k < 0) (hn : 2 ≤ n) :
    1 ≤ D k n ∧ powerLawD k n ≤ 2 * D k n ∧ D k n ≤ powerLawD k n := by
  have h : 1 ≤ n := by omega
  rw [← classical]
  exact Deterministic.multiplicative hn (law h k) (ordered h hk)

theorem quantum_bound (hk : k < 0) (hn : 2 ≤ n) :
    1 ≤ Q k n ∧ powerLawQ k n ≤ 3 * Q k n ∧
    Q k n ≤ Real.pi * Real.exp 1 * powerLawQ k n := by
  have h : 1 ≤ n := by omega
  rw [← quantum]
  exact Strategy.multiplicative hn (law h k) (ordered h hk)

theorem thetaD (hk : k < 0) : IsTheta atTop (D k) (powerLawD k) := by
  constructor
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨ha,_,he⟩ := classical_bound hk hn
    rw [Real.norm_of_nonneg (zero_le_one.trans ha),
      Real.norm_of_nonneg (zero_le_one.trans (ha.trans he)),one_mul]
    exact he
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨ha,hb,he⟩ := classical_bound hk hn
    rw [Real.norm_of_nonneg (zero_le_one.trans (ha.trans he)),
      Real.norm_of_nonneg (zero_le_one.trans ha)]
    exact hb

theorem thetaQ (hk : k < 0) : IsTheta atTop (Q k) (powerLawQ k) := by
  constructor
  · refine IsBigO.of_bound (Real.pi * Real.exp 1) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨ha,_,he⟩ := quantum_bound hk hn
    rw [Real.norm_of_nonneg (zero_le_one.trans ha),
      Real.norm_of_nonneg (zero_le_one.trans (powerLawQ_ge_one k hk n (by omega)))]
    exact he
  · refine IsBigO.of_bound 3 ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨ha,hb,_⟩ := quantum_bound hk hn
    rw [Real.norm_of_nonneg (zero_le_one.trans (powerLawQ_ge_one k hk n (by omega))),
      Real.norm_of_nonneg (zero_le_one.trans ha)]
    exact hb

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
