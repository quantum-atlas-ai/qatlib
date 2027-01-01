/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Coupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Initial and final hopping rates of the search path

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- Retaining only the zero mode gives an unbounded lower envelope. -/
theorem coupling_floor (n d : ℕ) [NeZero n] (y : ℝ) :
    y^2 / (n:ℝ)^d ≤ coupling n d y := by
  rw [coupling_sum]
  apply div_le_div_of_nonneg_right _ (volume_pos n d).le
  have h := single_le_sum (f:=fun m : V n d => y^2 * kernel m y)
    (fun m _ => mul_nonneg (sq_nonneg _) (kernel_range m y).1.le) (mem_univ 0)
  rwa [kernel_origin,mul_one] at h

/-- The nonzero modes contribute at most the finite first lattice moment. -/
theorem coupling_ceiling (n d : ℕ) [NeZero n] (y : ℝ) :
    coupling n d y ≤ y^2 / (n:ℝ)^d + ThetaSums.latSum1 n d := by
  have h := sum_le_sum (s:=rest n d) (f:=fun m => y^2*kernel m y)
    (g:=fun m => (energy m)⁻¹) (by
      intro m hm
      rw [← one_div,le_div_iff₀ (rest_pos hm)]
      linarith [kernel_identity m y,(kernel_range m y).1])
  rw [mean_sum] at h
  rw [coupling_sum,← add_sum_erase _ _ (mem_univ 0),kernel_origin,mul_one,add_div]
  exact add_le_add_right ((div_le_iff₀ (volume_pos n d)).mpr
    (h.trans_eq (mul_comm _ _))) _

/-- Every larger coupling has a nonnegative parameter at or above the
specified one, so an initial ramp can start arbitrarily far above the crossing. -/
theorem coupling_surjective (n d : ℕ) [NeZero n] (hy : 0 ≤ y) {u : ℝ}
    (hu : coupling n d y ≤ u) : ∃ z, y ≤ z ∧ coupling n d z = u := by
  let z := y + |u| * (n:ℝ)^d + 1
  have hn := volume_pos n d
  have hz : y ≤ z := by unfold z;linarith [mul_nonneg (abs_nonneg u) hn.le]
  have hu' : u ≤ coupling n d z := by
    refine le_trans ?_ (coupling_floor n d z)
    rw [le_div_iff₀ hn]
    have h : u * (n:ℝ)^d ≤ |u| * (n:ℝ)^d := mul_le_mul_of_nonneg_right (le_abs_self _) hn.le
    unfold z
    nlinarith [mul_nonneg (abs_nonneg u) hn.le,sq_nonneg (y+|u| * (n:ℝ)^d)]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hz
    (coupling_continuous n d).continuousOn (show u ∈ Set.Icc _ _ from ⟨hu,hu'⟩)
  exact ⟨x,hx.1,he⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
