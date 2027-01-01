/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AngleBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A dimension-uniform angular Taylor estimate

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

/-- Euclidean squared radius in real coordinates, matching the lattice
sum of squares. -/
theorem real_radius (x : Space d) : ∑ i, (x i)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]

/-- The sum of fourth powers is bounded by the fourth power of the
Euclidean radius. -/
theorem fourth_radius (x : Space d) : ∑ i, (x i)^4 ≤ ‖x‖^4 := by
  have h (i : Fin d) : (x i)^2 ≤ ‖x‖^2 := by
    have hx := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at hx
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  calc
    _ ≤ ∑ i, (x i)^2 * ‖x‖^2 := by
      exact sum_le_sum fun i _ => by
        rw [show (x i)^4 = (x i)^2 * (x i)^2 by ring]
        exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,real_radius];ring

/-- Upper and lower quadratic bounds valid up to every face of the
fundamental cube, with a fourth-order error at the origin. -/
theorem angular_band {x : Space d} (hx : x ∈ cell d) :
    16 * ‖x‖^2 ≤ band (angles x) ∧ 0 ≤ parabola ‖x‖ - band (angles x) ∧
    parabola ‖x‖ - band (angles x) ≤ 4*π^4 * ‖x‖^4 := by
  have h1 := sum_le_sum (s:=univ) fun i _ => (component_bounds (coordinate_half hx i)).1
  have h2 := sum_nonneg (s:=univ) fun i _ => (component_bounds (coordinate_half hx i)).2.1
  have h3 := sum_le_sum (s:=univ) fun i _ => (component_bounds (coordinate_half hx i)).2.2
  rw [← mul_sum,real_radius] at h1
  unfold parabola at h2 h3 ⊢
  rw [sum_sub_distrib,← mul_sum,real_radius] at h2
  rw [sum_sub_distrib,← mul_sum,real_radius] at h3
  conv_rhs at h3 => rw [← mul_sum]
  rw [band_angles]
  exact ⟨h1,h2,h3.trans (mul_le_mul_of_nonneg_left (fourth_radius x) (by positivity))⟩

/-- Every vector in the open half-radius ball represents an angle strictly
inside the fundamental cube. -/
theorem ball_in_cell (d : ℕ) : Metric.ball (0 : Space d) (1/2) ⊆ cell d := by
  intro x hx i
  rw [Metric.mem_ball,dist_zero_right] at hx
  have h := (PiLp.norm_apply_le x i).trans_lt hx
  rw [Real.norm_eq_abs,abs_lt] at h
  exact ⟨by linarith [h.1],h.2.le⟩

/-- The inverse coefficient of the Euclidean quadratic symbol. -/
def radialFactor : ℝ := (4 * Real.pi^2)⁻¹

/-- Its value lies in the closed unit interval. -/
theorem radial_range : 0 ≤ radialFactor ∧ radialFactor ≤ 1 := by
  unfold radialFactor
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi])⟩

/-- Uniform comparison after the leading singularity is removed. -/
theorem radial_error {x : Space d} (hx : x ∈ cell d) (hr : 0 < ‖x‖) :
    |‖x‖^2 / band (angles x) - radialFactor| ≤ π^2 * ‖x‖^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := angular_band hx
  have hb : 0 < band (angles x) := lt_of_lt_of_le (by positivity) h₁
  unfold parabola at h₂ h₃
  have hc : radialFactor ≤ ‖x‖^2 / band (angles x) := by
    rw [radialFactor,← one_div,div_le_div_iff₀ (by positivity) hb]
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hc),radialFactor]
  have hp := Real.pi_pos
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ π^4 * ‖x‖^2),
    show 0 ≤ π^4 * ‖x‖^4 by positivity]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
