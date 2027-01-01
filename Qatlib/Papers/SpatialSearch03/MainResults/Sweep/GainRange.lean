/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.CouplingRange
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The part of the planar path where the coupling is large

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

open ThetaSums

/-- A nonzero mode contributes the reciprocal energy up to an error
controlled by its squared reciprocal. -/
theorem kernel_deficit {m : V n d} (hm : m ∈ rest n d) (y : ℝ) :
    y^2*((energy m)⁻¹ - y^2*kernel m y) ≤ (energy m)⁻¹^2 := by
  have he := rest_pos hm
  have hx : (energy m)⁻¹ - y^2*kernel m y = (energy m)⁻¹ * kernel m y := by
    apply mul_left_cancel₀ he.ne'
    rw [mul_sub,mul_inv_cancel₀ he.ne',← mul_assoc (energy m) (energy m)⁻¹,mul_inv_cancel₀ he.ne']
    linarith [kernel_identity m y]
  have hu : y^2*kernel m y ≤ (energy m)⁻¹ := by
    rw [← one_div,le_div_iff₀ he]
    linarith [kernel_identity m y,(kernel_range m y).1]
  rw [hx,mul_left_comm, sq (energy m)⁻¹]
  exact mul_le_mul_of_nonneg_left hu (inv_pos.mpr he).le

/-- A finite-size bound on the deficit of the actual rate from the
first moment, without a singular denominator at y = 0. -/
theorem coupling_deficit (n d : ℕ) [NeZero n] (y : ℝ) :
    y^2 * ((n:ℝ)^d * (latSum1 n d - coupling n d y)) ≤ width n d ^ 2 := by
  have hx := sum_le_sum (s:=rest n d) (fun _ hm => kernel_deficit hm y)
  rw [← mul_sum,sum_sub_distrib,mean_sum,← width_sq] at hx
  have hu := sum_le_sum_of_subset_of_nonneg (subset_univ (rest n d))
    (f:=fun m => y^2*kernel m y) (fun m _ _ => mul_nonneg (sq_nonneg _) (kernel_range m y).1.le)
  rw [mul_sub ((n:ℝ)^d),coupling_sum,mul_div_cancel₀ _ (volume_pos n d).ne']
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (le_refl _) hu) (sq_nonneg _)) hx

/-- The planar width grows at most as the volume. -/
theorem planar_width (n : ℕ) [NeZero n] : width n 2 ≤ (n:ℝ)^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [width_sq_volume,sq ((n:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (by linarith [second_square_bound n,sq_nonneg (n:ℝ)])
    (sq_nonneg _)

/-- Above the cutoff W/g for the squared coordinate, at most g
has been lost from the first moment on the square torus. -/
theorem planar_gain {g : ℝ} (hy : 0 < y) (hw : width n 2 ≤ g*y^2)
    (hg : 2*g ≤ latSum1 n 2) : g ≤ coupling n 2 y := by
  have hx := coupling_deficit n 2 y
  have he : width n 2 ^ 2 ≤ g*y^2*(n:ℝ)^2 := by
    rw [sq (width n 2)]
    exact mul_le_mul hw (planar_width n) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hw)
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos hy) (volume_pos n 2))
  linarith [mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg y) (volume_pos n 2).le)]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
