/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.ExampleAngle
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distinguishing 596 iterations from both adjacent integers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw


private theorem upper (j : ℕ) (hj : j ≤ 597) {u : ℝ}
    (hu : partialSum ((2*(j:ℝ)+1)*0.000976562656) 1 9 < u) :
    prob sample j < u^2 := by
  refine pow_lt_pow_left₀ (sample_upper j hj hu) ?_ (by norm_num)
  have hl : 0 < sample := by linarith [sample_angle.1]
  have he : (j:ℝ) ≤ 597 := by exact_mod_cast hj
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [Real.pi_gt_three,sample_angle.2])

theorem before : prob sample 595 < 0.842781198 := by
  exact (upper 595 (by decide) (u := 0.918031153)
    (by norm_num [partialSum,term,Finset.sum_range_succ])).trans (by norm_num)

theorem after : prob sample 597 < 0.845614514 := by
  exact (upper 597 (by decide) (u := 0.919573006)
    (by norm_num [partialSum,term,Finset.sum_range_succ])).trans (by norm_num)

/-- Certified probability in the quoted table example. -/
theorem at596 : prob sample 596 ∈ Set.Ioo (0.844200476:ℝ) 0.844200482 := by
  refine ⟨?_,(upper 596 (by decide) (u := 0.918803832)
    (by norm_num [partialSum,term,Finset.sum_range_succ])).trans (by norm_num)⟩
  have hl : (0.918803829:ℝ) < Real.sin (1193*0.000976562655) := by
    refine lt_of_lt_of_le ?_ (sine (by norm_num) (by norm_num)).1
    norm_num [partialSum,term,Finset.sum_range_succ]
  have hs : Real.sin (1193*0.000976562655) ≤ Real.sin (1193*sample) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_three,sample_angle.2]) (by linarith [sample_angle.1])
  unfold prob
  norm_num
  nlinarith only [hl.trans_le hs]

/-- Expected iterations round to 706. Multiplying by two and adding a
verification changes the clock used for each attempt. -/
theorem mean596 : (596:ℝ)/prob sample 596 ∈ Set.Ioo (705.99:ℝ) 706 := by
  have hp : 0 < prob sample 596 := by linarith [at596.1]
  rw [Set.mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [at596.1,at596.2]

/-- The adjacent discrete slopes bracket the normalized success rate of
the proposed length throughout the interval of per-attempt charges. -/
theorem slopes {d : ℝ} (hl : 0 ≤ d) (hu : d ≤ 1) :
    prob sample 597 - prob sample 596 < prob sample 596 / (596+d) ∧
      prob sample 596 / (596+d) < prob sample 596 - prob sample 595 := by
  have hp : 0 < 596+d := by linarith
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> nlinarith only [before,after,at596.1,at596.2,hl,hu]

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
