/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The hyperbolic scale of the planar row correction

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

theorem sqrt_one_square_upper (s : ℝ) : Real.sqrt (1+s^2) ≤ 1 + s^2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg s,sq_nonneg (s^2)]

/-- Uniform estimates on the inverse hyperbolic sine, including its cubic
remainder. -/
theorem arsinh_bounds {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    s/2 ≤ arsinh s ∧ arsinh s ≤ s ∧ s - arsinh s ≤ s^3 := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope Real.arsinh
    (fun t => (Real.sqrt (1 + t^2))⁻¹) hs
    Real.differentiable_arsinh.continuous.continuousOn (fun t _ => Real.hasDerivAt_arsinh t)
  rw [arsinh_zero,sub_zero,sub_zero] at he
  have hp : arsinh s ≤ s := by
    simpa using (self_le_sinh_iff.mpr (arsinh_nonneg_iff.mpr hs.le))
  have hh := (sqrt_one_square_upper c).trans
    (add_le_add_right (pow_le_pow_left₀ hc.1.le hc.2.le 2) 1)
  have hl := inv_anti₀ (by positivity) hh
  rw [he,le_div_iff₀ hs,← div_eq_inv_mul,div_le_iff₀ (by positivity)] at hl
  have h0 := arsinh_pos_iff.mpr hs
  have h1 : s^2 ≤ 1 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 h0.le
  have h3 := mul_le_mul_of_nonneg_right hp (sq_nonneg s)
  exact ⟨by linarith,hp,by linarith⟩

/-- Effective denominator of the row weight after scaling by side length. -/
def windingWeight (n k : ℕ) : ℝ :=
  n * sin (π*((k:ℝ)/n)) * Real.sqrt (1 + sin (π*((k:ℝ)/n))^2)

/-- Half of the exponent in the finite correction. -/
def windingScale (n k : ℕ) : ℝ := n * arsinh (sin (π*((k:ℝ)/n)))

/-- Comparison with the linear small-angle approximation, uniformly up to
and including the midpoint of an even grid. -/
theorem winding_comparison {k : ℕ} (hk : 0 < k) (h : 2*k ≤ n) :
    (k:ℝ) ≤ windingScale n k ∧ windingScale n k ≤ π*k ∧
    (k:ℝ) ≤ windingWeight n k ∧
    π*k - windingScale n k ≤ 2*π^3 * (k:ℝ)^3 / (n:ℝ)^2 ∧
    |windingWeight n k - π*k| ≤ 2*π^3 * (k:ℝ)^3 / (n:ℝ)^2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu : 0 < (k:ℝ) := by exact_mod_cast hk
  have he : 2*(k:ℝ) ≤ n := by exact_mod_cast h
  let t := π*((k:ℝ)/n)
  have ht : 0 < t := by unfold t;positivity
  have ht' : t ≤ π/2 := by
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_left he pi_pos.le]
  have hl : 2*(k:ℝ)/n ≤ sin t := by
    refine le_trans (le_of_eq ?_) (Real.mul_le_sin ht.le ht')
    unfold t
    field_simp
  have hp := (by positivity : (0:ℝ)<2*(k:ℝ)/n).trans_le hl
  obtain ⟨hl1,hl2,hl3⟩ := arsinh_bounds hp (sin_le_one _)
  have hlow := (div_le_iff₀ hn).mp hl
  have h1 : 1 ≤ Real.sqrt (1 + sin t^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (sin t)])
  have h2 := mul_le_mul_of_nonneg_left h1 hp.le
  have h3 := mul_le_mul_of_nonneg_left (sqrt_one_square_upper (sin t)) hp.le
  have h4 := pow_le_pow_left₀ hp.le (sin_le ht.le) 3
  have h5 := sin_ge_sub_cube ht.le
  have h6 := sin_le ht.le
  have ha : n*t = π*k := by unfold t; field_simp
  have hb : 2*n*t^3 = 2*π^3 * (k:ℝ)^3 / (n:ℝ)^2 := by unfold t;field_simp
  rw [← ha,← hb]
  unfold windingScale windingWeight
  change (k:ℝ) ≤ n * arsinh (sin t) ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨by nlinarith, mul_le_mul_of_nonneg_left (hl2.trans h6) hn.le,?_,?_,?_⟩
  · change (k:ℝ) ≤ n * sin t * _
    linarith [mul_le_mul_of_nonneg_left h2 hn.le]
  · have hr : t - arsinh (sin t) ≤ 2*t^3 := by linarith [show 0 < t^3 by positivity]
    exact le_trans (by rw [mul_sub])
      ((mul_le_mul_of_nonneg_left hr hn.le).trans_eq (by ring))
  · rw [abs_le]
    have hr : sin t * Real.sqrt (1+sin t^2) - t ≤ 2*t^3 :=
      by linarith [show 0 < t^3 by positivity]
    have hr' : -(2*t^3) ≤ sin t * Real.sqrt (1+sin t^2) - t :=
      by linarith [show 0 < t^3 by positivity]
    change -(2*n*t^3) ≤ n * sin t * _ - n*t ∧ n * sin t * _ - n*t ≤ _
    constructor <;> linarith [mul_le_mul_of_nonneg_left hr hn.le,
      mul_le_mul_of_nonneg_left hr' hn.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
