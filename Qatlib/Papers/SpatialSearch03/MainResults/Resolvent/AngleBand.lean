/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Angles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Quadratic comparison for the lattice dispersion in angular coordinates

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

/-- The Euclidean quadratic approximation to the dispersion. -/
def parabola (r : ℝ) := 4 * π^2 * r^2

/-- A single coordinate contributes an exact sine square. -/
theorem angular_component (x : ℝ) :
    2 * (1 - ((Circle.exp (2 * π * x) : Circle) : ℂ).re) =
      4 * Real.sin (π * |x|)^2 := by
  have h : Real.sin (π * |x|)^2 = Real.sin (π*x)^2 := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,Real.sin_neg,neg_sq]
  rw [h,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,mul_assoc (2:ℝ),Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (π*x)]

/-- The elementary dispersion bound includes a quartic Taylor remainder. -/
theorem component_bounds {x : ℝ} (hx : |x| ≤ 1/2) :
    16*x^2 ≤ 4 * Real.sin (π * |x|)^2 ∧
    0 ≤ parabola x - 4 * Real.sin (π * |x|)^2 ∧
    parabola x - 4 * Real.sin (π * |x|)^2 ≤ 4*π^4*x^4 := by
  let u := π * |x|
  have hu : 0 ≤ u := by unfold u; positivity
  have hl : 2*|x| ≤ Real.sin u := by
    have h1 := Real.mul_le_sin hu (by unfold u;nlinarith [Real.pi_pos])
    refine le_trans (le_of_eq ?_) h1
    unfold u
    have := Real.pi_pos
    field_simp
  have hs := (by positivity : (0:ℝ) ≤ 2*|x|).trans hl
  have hh := Real.sin_le hu
  have he : u^2 = π^2*x^2 := by unfold u;rw [mul_pow,sq_abs]
  have h4 : u^4 = π^4*x^4 := by
    rw [show u^4 = (u^2)^2 by ring,he];ring
  change 16*x^2 ≤ 4 * Real.sin u ^ 2 ∧ _
  unfold parabola
  refine ⟨?_,?_,?_⟩
  · have h := pow_le_pow_left₀ (by positivity) hl 2
    rw [mul_pow,sq_abs] at h
    linarith
  · change 0 ≤ 4*π^2*x^2 - 4*Real.sin u^2
    linarith [pow_le_pow_left₀ hs hh 2]
  · have h1 : u - Real.sin u ≤ u^3/6 := by linarith [Real.sin_ge_sub_cube hu]
    have h2 : Real.sin u + u ≤ 2*u := by linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    change 4*π^2*x^2 - 4*Real.sin u^2 ≤ 4*π^4*x^4
    linarith [show 0 ≤ u^4 by positivity]

/-- Every coordinate in the centered half-open cell is in the half-period. -/
theorem coordinate_half {x : Space d} (hx : x ∈ cell d) (i : Fin d) : |x i| ≤ 1/2 := by
  obtain ⟨ha,hb⟩ := hx i
  exact abs_le.mpr ⟨by linarith,hb⟩

/-- The Fourier symbol is an exact sum of nonnegative sine squares. -/
theorem band_angles (x : Space d) :
    band (angles x) = ∑ i, 4 * Real.sin (π * |x i|)^2 := by
  rw [band,mul_sum]
  exact sum_congr rfl fun i _ => angular_component (x i)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
