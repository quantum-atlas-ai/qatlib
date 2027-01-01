/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Digits
public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Lower
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact one-solution angle for the table of size 2²⁰
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw


/-- The angle for the numerical comparison in Section 3. -/
def sample := Real.arcsin (1/1024)

theorem sample_sine : Real.sin sample = 1/1024 :=
  Real.sin_arcsin (by norm_num) (by norm_num)

/-- The coarse cubic estimate alone does not separate the neighbouring
integer costs once verification is included. -/
theorem sample_angle : (0.000976562655:ℝ) < sample ∧ sample < 0.000976562656 := by
  have hl := (sine (x := 0.000976562655) (by norm_num) (by norm_num)).2
  have hu := (sine (x := 0.000976562656) (by norm_num) (by norm_num)).1
  norm_num [partialSum,term,Finset.sum_range_succ] at hl hu
  rw [sample,Real.lt_arcsin_iff_sin_lt'
      (by constructor <;> linarith [Real.pi_gt_three]),
    Real.arcsin_lt_iff_lt_sin' (by constructor <;> linarith [Real.pi_gt_three])]
  constructor <;> linarith only [hl,hu]

/-- A uniformly valid upper sine enclosure for checking the neighbours. -/
theorem sample_upper (j : ℕ) (hj : j ≤ 597) {u : ℝ}
    (hu : partialSum ((2*(j:ℝ)+1)*0.000976562656) 1 9 < u) :
    Real.sin ((2*(j:ℝ)+1)*sample) < u := by
  have he : (j:ℝ) ≤ 597 := by exact_mod_cast hj
  have hr : (2*(j:ℝ)+1)*0.000976562656 ≤ 5/4 := by linarith
  have hp : 0 < sample := by linarith [sample_angle.1]
  refine lt_of_le_of_lt ?_ ((sine (by positivity) hr).2.trans_lt hu)
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · linarith only [Real.pi_pos,show 0 ≤ (2*(j:ℝ)+1)*sample by positivity]
  · linarith only [hr,Real.pi_gt_three]
  · exact mul_le_mul_of_nonneg_left sample_angle.2.le (by positivity)

/-- At 804 iterations the physical failure probability is below one
quarter of a part per million. -/
theorem near_certain : 1 - prob sample 804 < 0.00000025 := by
  let a := (2*((804:ℕ):ℝ)+1)*sample
  have hl : 0 ≤ a-pi/2 := by
    unfold a;norm_num;linarith [sample_angle.1,Real.pi_lt_d6]
  have hu : a-pi/2 < 0.0005 := by
    unfold a;norm_num;linarith [sample_angle.2,Real.pi_gt_d6]
  have hs := Real.sin_sq_le_sq (x := a-pi/2)
  rw [Real.sin_sub_pi_div_two,neg_sq] at hs
  change 1 - Real.sin a^2 < _
  nlinarith only [Real.sin_sq_add_cos_sq a,hs,hl,hu]

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
