/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedRadical
public import Qatlib.Papers.WongMultimark16.Search.Physical.FullWindow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A rigorous inverse-size expansion of the packed critical rate

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- Both radicals dominate one. The omitted coefficient is between
−5 and 0 at every positive size. -/
theorem adjust_bounds (hd : 0 < d) (hx : 0 < x) : 0 ≤ adjust d x ∧ adjust d x ≤ d := by
  have hh : 1 ≤ radicalRoot d x :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  unfold adjust
  exact ⟨by unfold radicalRoot; positivity,
    (div_le_iff₀ (by linarith : 0 < 1+radicalRoot d x)).mpr (by nlinarith)⟩

/-- The crossing lies below the second-order prescription. -/
theorem packed_bounds (hx : 0 < x) :
    1 ≤ packedRate x ∧ 0 ≤ 1+3*x-packedRate x ∧ 1+3*x-packedRate x ≤ 5*x^2 := by
  have h₁ := adjust_bounds (by norm_num : (0:ℝ) < 1) hx
  have h₂ := adjust_bounds (by norm_num : (0:ℝ) < 2) hx
  constructor
  · rw [packedRate,adjust_eq (by norm_num) hx,adjust_eq (by norm_num) hx]
    nlinarith [h₁.1,h₂.1]
  rw [packed_expansion hx,sub_sub_cancel]
  refine ⟨by positivity,?_⟩
  rw [mul_comm (5:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [h₁.1,h₁.2,h₂.1,h₂.2]

/-- The rationalized correction is continuous through zero. -/
theorem adjust_limit (d : ℝ) :
    Tendsto (fun m : ℕ => adjust d (1/m)) atTop (𝓝 d) := by
  have h₀ := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  have he := Tendsto.sqrt ((h₀.const_mul (4*d)).const_add 1)
  have hp := tendsto_const_nhds (x := 2*d) |>.div (he.const_add 1) (by norm_num)
  simpa [Pi.div_def,adjust,radicalRoot,show 2*d/(1+1) = d by ring] using hp

/-- The true limit of the second-order coefficient is −5. -/
theorem packed_limit :
    Tendsto (fun m : ℕ => (m:ℝ)^2*(packedRate (1/m)-(1+3/m))) atTop (𝓝 (-5)) := by
  have he := (((adjust_limit 2).pow 2).add ((adjust_limit 1).pow 2)).neg
  norm_num only [show -((2:ℝ)^2+1^2) = -5 by norm_num] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [packed_expansion (by positivity)]
  field_simp
  ring

/-- The exact radical belongs to the actual full-graph window. -/
theorem packed_tuned : FullTuned (fun m => packedRate (1/m)) := by
  have ht : Tendsto (fun m : ℕ => Real.sqrt m*((1+3/m)-1)) atTop (𝓝 0) := full_family 3
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (packed_bounds (by positivity)).1)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have h := (packed_bounds (by positivity : 0 < (1:ℝ)/m)).2.1
  rw [show 3 / (m:ℝ) = 3*(1/m) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
