/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.ProbabilityCore.EmpiricalStats.BudgetedSelection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum

/-!
# Consumers of finite benchmark summaries

The records below distinguish the lowest training loss from the cheapest reported run.
Two targets and multiple checkpoints are available. The gradient example uses the
Euclidean norm in two dimensions.
-/

namespace QatlibTests.EmpiricalStatsRegression

open Qatlib.Foundations.ProbabilityCore.EmpiricalStats
open scoped BigOperators NNReal

set_option autoImplicit false
set_option warningAsError true

/-- The two observed costs have geometric mean three. -/
theorem two_instance_geometric_mean :
    geometricMean (Finset.univ : Finset (Fin 2)) (fun i => if i = 0 then 1 else 9) = 3 := by
  unfold geometricMean
  rw [Fin.prod_univ_two]
  simp only [Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The two inner summaries can be flattened when both instances use the same two starts. -/
theorem balanced_starts :
    geometricMean (Finset.univ : Finset (Fin 2))
        (fun i => geometricMean (Finset.univ : Finset (Fin 2))
          (fun s => if i = s then 1 else 9)) =
      geometricMean ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2)))
        (fun p => if p.1 = p.2 then 1 else 9) := by
  exact geometric_mean_product (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 2)) (fun i s => if i = s then 1 else 9)

/-- Unsorted observations with a repeat give an even-sample median of four. -/
theorem repeated_observations_median : median [10, 2, 6, 2] = 4 := by
  have h : ([10, 2, 6, 2] : List ℝ).Perm [2, 2, 6, 10] :=
    (List.perm_append_singleton 10 [2, 6, 2]).symm.trans
      ((List.Perm.swap 2 6 []).cons 2 |>.append_right [10])
  rw [median_eq_of_perm h]
  unfold median
  rw [List.mergeSort_eq_self (r := (· ≤ ·)) (by
    simp [List.pairwise_cons]
    norm_num)]
  change (2 + 6 : ℝ) / 2 = 4
  norm_num

/-- A strict paired cost win counts once and an equal cost contributes no win. -/
theorem paired_win_and_tie :
    pairedWins (Finset.univ : Finset (Fin 2))
      (fun i => if i = 0 then 2 else 7) (fun i => if i = 0 then 3 else 7) = {0} := by
  ext i
  by_cases hi : i = 0 <;> norm_num [mem_paired_wins, hi]

/-- With tied natural-number scores, the selector computes the least candidate identifier. -/
theorem tied_scores_choose_least :
    leastMinimizer ({3, 7} : Finset ℕ) (by simp) (fun _ => (5 : ℕ)) = 3 := by
  decide

/-- The two settings use the same two starts on each instance. -/
private def starts (_ : Fin 2) : Finset (Fin 2) := Finset.univ

/-- Each instance has both available starts. -/
private theorem starts_nonempty (i : Fin 2) : (starts i).Nonempty :=
  ⟨0, Finset.mem_univ _⟩

/-- The matching start wins on training loss but has a higher reported cost than
the other start. Changing the reporting target or checkpoint changes the cost. -/
private noncomputable def observed (setting i start : Fin 2) (budget : ℕ) :
    RunObservation (Fin 2) where
  trainingLoss := if start = i then 0 else 1
  targetProbability target := if target = 0 then 1 / 4 else 1 / 2
  targetProbability_le_one target := by
    split
    · exact (div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 4)).2 (by norm_num)
    · exact (div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).2 (by norm_num)
  targetCost target :=
    (if start = i then ((2 + i.val : ℕ) : ℝ≥0) else 1) * (if setting = 0 then 1 else 2) +
      (if budget = 400 ∧ target = 0 then 0 else 20)

/-- The selected cost comes from the loss minimizer at the fixed target and checkpoint. -/
theorem selected_cost_at_checkpoint (setting i : Fin 2) :
    selectedCost starts starts_nonempty 400 0 observed setting i =
      ((2 + i.val : ℕ) : ℝ≥0) * (if setting = 0 then 1 else 2) := by
  obtain ⟨s, _, hr, hmin⟩ := selected_run_spec (starts_nonempty i) 400 (observed setting i)
  have hs : s = i := by
    by_contra h
    have hi := hmin i (Finset.mem_univ _)
    norm_num [observed, h] at hi
  subst s
  unfold selectedCost
  rw [hr]
  simp [observed]

/-- The two nonconstant cost columns give a fixed-budget paired improvement by a factor of two. -/
theorem fixed_budget_two_instance_ratio :
    geometricMean Finset.univ (selectedCost starts starts_nonempty 400 0 observed 0) /
        geometricMean Finset.univ (selectedCost starts starts_nonempty 400 0 observed 1) ≤ 1 / 2 := by
  apply fixed_budget_cost_ratio_le Finset.univ Finset.univ_nonempty
  · intro i _
    rw [selected_cost_at_checkpoint]
    norm_num
  · intro i _
    rw [selected_cost_at_checkpoint, selected_cost_at_checkpoint]
    norm_num
    rw [mul_left_comm, div_mul_cancel₀ _ (by norm_num), mul_one]

/-- Of the tested depths, the deeper setting has the lower tuning summary on this cohort. -/
theorem selects_depth_on_tuning_cohort :
    selectDepth {1, 3} (by simp) ({0} : Finset (Fin 2))
      (fun d i => if d = 3 ∧ i = 0 then 1 else 2) = 3 := by
  have h := select_depth_spec (depths := {1, 3}) (by simp)
    ({0} : Finset (Fin 2)) (fun d i => if d = 3 ∧ i = 0 then 1 else 2)
  rcases Finset.mem_insert.mp h.1 with h1 | h3
  · have hle := h.2 3 (by simp)
    rw [h1] at hle
    norm_num [geometricMean] at hle
  · exact Finset.mem_singleton.mp h3

/-- With no tuning observations, both tested depths tie and the smaller one is selected. -/
theorem empty_tuning_selects_least_depth :
    selectDepth {1, 3} (by simp) (∅ : Finset (Fin 2))
      (fun d i => if d = 3 ∧ i = 0 then 1 else 2) = 1 := by
  have h := select_depth_spec (depths := {1, 3}) (by simp)
    (∅ : Finset (Fin 2)) (fun d i => if d = 3 ∧ i = 0 then 1 else 2)
  have hle : selectDepth {1, 3} (by simp) (∅ : Finset (Fin 2))
      (fun d i => if d = 3 ∧ i = 0 then 1 else 2) ≤ 1 := by
    unfold selectDepth
    apply least_minimizer_le
    exact mem_minimizers.mpr ⟨by simp, by simp [geometricMean]⟩
  have hmem := h.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

/-- A real two-dimensional gradient with both coordinates nonzero. -/
private noncomputable def gradient : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => if i = 0 then 3 else 4)

/-- Both Euclidean coordinates contribute to the norm. -/
theorem gradient_norm : ‖gradient‖ = 5 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  norm_num [gradient]
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- A single bound on both gradient perturbations bounds the change in their average norm. -/
theorem paired_euclidean_gradients :
    |arithmeticMean (Finset.univ : Finset (Fin 2)) (fun _ => ‖gradient‖) -
      arithmeticMean Finset.univ (fun i : Fin 2 => ‖if i = 0 then gradient else 0‖)| ≤ 5 := by
  apply abs_mean_norm_sub_le Finset.univ_nonempty
  intro i _
  by_cases hi : i = 0 <;> simp [hi, gradient_norm]

#print axioms geometric_mean_pow_card
#print axioms geometric_mean_div
#print axioms geometric_mean_product
#print axioms median_eq_of_perm
#print axioms median_mem_interval
#print axioms mem_paired_wins
#print axioms least_minimizer_le
#print axioms selected_run_spec
#print axioms fixed_budget_two_instance_ratio
#print axioms selects_depth_on_tuning_cohort
#print axioms paired_euclidean_gradients

end QatlibTests.EmpiricalStatsRegression
