/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.RareEvent
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.SampleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Boundaries of the transfer from random instances

In a sequence of simple two-regular graphs the joint measured tail
vanishes while conditioning on the rare long cycle leaves a fixed
positive tail. A separate scalar example shows why a loss that
shrinks with the degree need not survive the degree limit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling

open Circuit Filter Topology
open scoped Classical

variable {k D p : ℕ} (β γ : Fin p → ℝ)

/-- A conditional output tail is a probability for every sample. -/
theorem tail_bounds (S : Draw k D) (i : Fin S.count) (c : ℝ) :
    0 ≤ tail β γ S i c ∧ tail β γ S i c ≤ 1 := by
  constructor
  · refine Finset.sum_nonneg fun x _ => ?_
    split
    · exact probability_nonneg _ _ _ _
    · exact le_rfl
  · refine le_trans ?_ (probability_total β γ (cost (S.edges i) (S.signs i) D)).le
    refine Finset.sum_le_sum fun x _ => ?_
    split
    · exact le_rfl
    · exact probability_nonneg _ _ _ _

/-- For any one-layer angles only the long cycle can exceed two thirds. -/
theorem joint_rare (j : ℕ) (b g : Fin 1 → ℝ) :
    joint b g (mixture j) (2/3) =
      rare j * tail b g (mixture j) (0 : Fin 2) (2/3) := by
  change (∑ i : Fin 2, (mixture j).mass i * tail b g (mixture j) i (2/3)) = _
  rw [Fin.sum_univ_two, triangle_tail, mul_zero, add_zero]
  rfl

/-- The unconditional probability of exceeding two thirds tends to
zero, even with fresh angles at every size. -/
theorem joint_vanishes (b g : ℕ → Fin 1 → ℝ) :
    Tendsto (fun j => joint (b j) (g j) (mixture j) (2/3)) atTop (𝓝 0) := by
  have hr : Tendsto rare atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero ?_ ?_ hr
  · intro j
    rw [joint_rare]
    exact mul_nonneg (by unfold rare; positivity) (tail_bounds _ _ _ _ _).1
  · intro j
    rw [joint_rare]
    exact mul_le_of_le_one_right (by unfold rare; positivity) (tail_bounds _ _ _ _ _).2

/-- The large-girth outcome has fixed mean three quarters. Given
that outcome, the chance of clearing two thirds is at least one twelfth. -/
theorem conditional_tail (j : ℕ) :
    1/12 ≤ tail eighth eighth (mixture j) (0 : Fin 2) (2/3) := by
  have he := fraction_tail eighth eighth (mixture j) (0 : Fin 2)
    (show (0:ℝ) ≤ 2/3 by norm_num)
  rw [mixture_mean j 0 (mixture_girth j)] at he
  linarith

/-- At unbounded size the joint tail vanishes, even though the
conditional mean exceeds the threshold on a positive-probability
girth event at every size. This tests only the conditioning step. -/
theorem rare_counterexample :
    Tendsto (fun j => (mixture j).sites) atTop atTop ∧
    Tendsto (fun j => joint eighth eighth (mixture j) (2/3)) atTop (𝓝 0) ∧
    ∀ j, 0 < girthMass (mixture j) 1 ∧
      1/12 ≤ joint eighth eighth (mixture j) (2/3) / girthMass (mixture j) 1 ∧
      2/3 < fraction ((mixture j).edges (0 : Fin 2))
        ((mixture j).signs (0 : Fin 2)) 1 eighth eighth := by
  refine ⟨?_, joint_vanishes _ _,fun j => ?_⟩
  · refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop a] with j hj
    change a ≤ (j+2)*3
    omega
  · have hr : 0 < rare j := by unfold rare; positivity
    rw [rare_mass,joint_rare,mul_div_cancel_left₀ _ hr.ne',mixture_mean j 0 (mixture_girth j)]
    exact ⟨hr,conditional_tail j,by norm_num⟩

/-- Strict loss at each degree alone need not give a strict limiting
ratio. This example concerns only that scalar limit inference. -/
theorem shrinking_loss (P : ℝ) (hP : 0 < P) :
    (∀ d, P * (1 - rare d) < P) ∧
      Tendsto (fun d => P * (1 - rare d) / P) atTop (𝓝 1) := by
  have hr : Tendsto rare atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · exact fun d => mul_lt_of_lt_one_right hP
      (sub_lt_self _ (show 0 < rare d by unfold rare; positivity))
  · simp only [mul_div_cancel_left₀ _ hP.ne']
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hr

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling
