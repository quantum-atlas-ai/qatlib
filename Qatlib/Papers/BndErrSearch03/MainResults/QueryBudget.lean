/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Schedule
public import Qatlib.Papers.BndErrSearch03.MainResults.SearchRepetitionCost

@[expose] public section

/-!
# Counting every verifier call in the search

This accounts for both directions of the checker, the interleaved
majority tests, and all final verifications in [HoyerMoscaDeWolf2003,
p. 7]. The prefactor is explicit and is not optimized.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

/-- A numerical coefficient independent of all input and register types. -/
def budget : ℝ := 320000

/-- The coefficient is strictly positive. -/
theorem budget_pos : 0 < budget := by norm_num [budget]

/-- The initial circuit uses one checker and each improvement adds exactly
the fresh checks charged to its new flag, on top of three previous circuits. -/
theorem round_recurrence (V : Verifier X I W) (i₀ : I) :
    (round V i₀ 0).calls = 1 ∧
    ∀ k, (round V i₀ (k+1)).calls = 3 * (round V i₀ k).calls + 12 * (k+6) + 1 := by
  refine ⟨rfl, fun k => ?_⟩
  rw [round, Experiment.advance_calls, samples]
  omega

/-- Geometric cost of the recursively amplified circuit. -/
theorem round_calls (V : Verifier X I W) (i₀ : I) (k : ℕ) :
    ((round V i₀ k).calls : ℝ) ≤ 51 * 3 ^ k := by
  have hu : (round V i₀ k).calls + 12 * k + 50 ≤ 51 * 3 ^ k := by
    induction k with
    | zero => rw [(round_recurrence V i₀).1]; norm_num
    | succ k ih =>
      rw [(round_recurrence V i₀).2 k, pow_succ]
      omega
  have ht : (round V i₀ k).calls ≤ 51 * 3 ^ k := by omega
  exact_mod_cast ht

private theorem check_budget (s : ℕ) :
    ((s : ℝ) + 1) * samples (precision s) ≤ 241 * 3 ^ s := by
  unfold samples precision
  push_cast
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [pow_succ]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) s]

/-- The call count of an entire stage, including one thousand verifications
at each scale, grows by at most a constant times three to the stage number. -/
theorem stage_calls (V : Verifier X I W) (i₀ : I) (s : ℕ) :
    ((stage V i₀ s).calls : ℝ) ≤ budget * 3 ^ s := by
  rw [stage, schedule_calls, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  push_cast
  have hu : ∑ j ∈ range (s+1), ((round V i₀ j).calls : ℝ) ≤ 51 * (3 ^ (s+1) / 2) := by
    refine (sum_le_sum fun j _ => round_calls V i₀ j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (SearchRepetitionCost.geom_sum_three_le _) (by norm_num)
  rw [pow_succ] at hu
  unfold budget
  linarith [check_budget s, show 0 ≤ (3 : ℝ) ^ s by positivity]

/-- Worst-case square-root query budget for the complete fixed circuit.
The size n is known, while the number of solutions is not. -/
theorem search_calls (V : Verifier X I W) (i₀ : I) :
    ((search V i₀).calls : ℝ) ≤ budget * Real.sqrt (Fintype.card I) := by
  have : Nonempty I := ⟨i₀⟩
  exact (stage_calls V i₀ _).trans (mul_le_mul_of_nonneg_left
    (last_sqrt Fintype.card_pos) budget_pos.le)

end Qatlib.Papers.BndErrSearch03.MainResults.Search
