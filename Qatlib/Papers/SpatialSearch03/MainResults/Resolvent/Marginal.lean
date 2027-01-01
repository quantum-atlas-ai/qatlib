/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LogTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Sharp logarithmic coefficients in dimensions two and four

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


open Real
variable [NeZero n]

/-- The bounded-error part of (42). The paper cites an additional
evaluation of the planar additive constant, which this bound does not use. -/
theorem planar_first_log (hn : 48 ≤ n) :
    |latSum1 n 2 - Real.log ((n:ℝ)^2) / (4 * π)| ≤ marginalBudget 2 1 := by
  obtain ⟨j,hj,hu⟩ := choose_cutoff (n:=n) (d:=2) (by omega)
  have hk : 2^j ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2+1)) hj.le
  have h1 := grid_error_upper (by decide : 2 ≤ 2) hj
  have h2 := grid_error_lower (by decide : 2 ≤ 2) hj hu
  norm_num only [Nat.sub_self,pow_zero,one_mul] at h1 h2
  have h3 : shellBudget 2 ≤ budget 2 := by unfold budget;linarith
  have he : |latSum1 n 2 - (∫ u : Torus 2, smooth j u ^ 1 ∂angular 2)| ≤ 2*budget 2 := by
    simp only [pow_one]
    change |latSum1 n 2 - approxMean 2 j| ≤ _
    exact abs_le.mpr ⟨by linarith [budget_ge 2],by linarith [budget_ge 2]⟩
  have h := log_transfer (by decide : 2 = 2*1) (by omega) hk hu he
  rw [coefficient_two] at h
  rw [Real.log_pow,Nat.cast_ofNat,show (2:ℝ)*Real.log n/(4*π) = (2*π)⁻¹*Real.log n by
    have := Real.pi_pos;field_simp;ring]
  exact h

/-- Formula (43) including the exact factor 1/(32π²) on log N.
The additive error is independent of the side length. -/
theorem fourth_second_log (hn : 80 ≤ n) :
    |latSum2 n 4 - Real.log ((n:ℝ)^4) / (32 * π^2)| ≤ marginalBudget 4 2 := by
  obtain ⟨j,hj,hu⟩ := choose_square (n:=n) (d:=4) (by omega)
  have hk : 2^j ≤ n := by omega
  have h1 := square_grid_upper (by decide : 4 ≤ 4) hj
  have h2 := square_grid_lower (by decide : 4 ≤ 4) hj hu
  norm_num only [Nat.sub_self,pow_zero,one_mul] at h1 h2
  have h3 : shellBudget 4 ≤ budget 4 := by unfold budget;linarith
  have he : |latSum2 n 4 - (∫ u : Torus 4, smooth j u ^ 2 ∂angular 4)| ≤ 2*budget 4 := by
    change |latSum2 n 4 - squareMean 4 j| ≤ _
    exact abs_le.mpr ⟨by linarith [budget_ge 4],by linarith [budget_ge 4]⟩
  have h := log_transfer (by decide : 4 = 2*2) (by omega) hk hu he
  rw [coefficient_four] at h
  rw [Real.log_pow,Nat.cast_ofNat,show (4:ℝ)*Real.log n/(32*π^2) = (8*π^2)⁻¹*Real.log n by
    have := Real.pi_pos;field_simp;ring]
  exact h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
