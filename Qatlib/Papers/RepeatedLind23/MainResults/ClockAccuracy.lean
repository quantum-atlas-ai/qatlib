/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ClockCost
public import Qatlib.Papers.RepeatedLind23.MainResults.EvenDisplay

@[expose] public section

/-!
# A sufficient schedule on the free-qubit family

The precision tends to zero as the bath count increases. The number of
passes stays within a fixed multiple of the budget in Corollary 2.1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

variable {d : ℕ}

theorem clock_strength :
    strength clock.ham 0 0 = 1 := by
  have hi : interaction (0 : Operator 2) = 0 := by
    ext i j
    simp [interaction]
  have hz : ‖clock.ham‖ = 1 := CStarRing.norm_of_mem_unitary pauliZ_unitary
  norm_num [strength, gamma, energy, hi, hz]

theorem clock_passes (hd : 0 < d) :
    let hm := show 0 < labels d by unfold labels; positivity
    (passes d : ℝ) ≤ 1600 * iterBudget hm clock (fun _ => 1) (Real.pi / 2) (1/d) := by
  intro hm
  have hp : 1 ≤ (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
  have h : maxGamma4 hm (fun _ => 1) = 1 := by
    simp only [maxGamma4, one_pow]
    exact Finset.sup'_const ⟨⟨0,hm⟩,Finset.mem_univ _⟩ _
  rw [iterBudget,h,mul_one]
  calc
    _ = 1600 * (1 / (1 / (d : ℝ)) * labels d) := by
      unfold passes labels
      push_cast
      field_simp
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left (sq_nonneg _)

theorem clock_accuracy (hd : 0 < d) :
    let m := labels d
    let t := Real.pi / 2
    let n := passes d
    correspondenceError clock (baths (m := m) clock.ham (fun _ => 0) (fun _ => 0) t n)
      (fun _ => state (1/2)) t n ≤ 1 / d := by
  intro m t n
  have hm : 0 < m := by unfold m labels; positivity
  have hn : 0 < n := by unfold n passes; positivity
  have ht : 0 < t := by unfold t; positivity
  have hs : t ≤ 2 := by unfold t; linarith [Real.pi_lt_four]
  have hn' : 2 ≤ (n : ℝ) := by
    unfold n passes
    push_cast
    linarith only [one_le_pow₀ (show (1 : ℝ) ≤ d by exact_mod_cast hd) (n := 5)]
  refine (limiting_bounds hm (clock_family m) (fun _ => by norm_num)
    (fun _ => 0) hn ht ((div_le_one (by positivity)).mpr (hs.trans hn'))).1.trans ?_
  have h₁ := clock_cost hm
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  have he : t^2 ≤ 4 := by nlinarith
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he
    (show (0 : ℝ) ≤ n by positivity)) (by positivity)).trans ?_
  unfold m n labels passes
  push_cast
  field_simp
  norm_num

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
