/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.XiSequence.XiBasic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Qatlib.Papers.AdversarySrch07.MainResults.XiSequence.XiConvolution
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Elliptic generating function for the squared central-binomial coefficients

The inverse square-root series, the Wallis moments, and the substitution
`s = sin θ ^ 2` give the real elliptic integral used in [ChildsLee2008], Corollary 5.
Here the parameter `z` multiplies `sin θ ^ 2` directly.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators ENNReal Interval Real
open MeasureTheory Set
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence

namespace Qatlib.Papers.AdversarySrch07.MainResults.EllipticGenerating

/-- The binomial series for the inverse square root has coefficients `xi k`. -/
theorem xi_hasSum_inv_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun k : ℕ => xi k * t ^ k) (1 / Real.sqrt (1 - t)) := by
  have hm : (-t : ℝ) ∈ Metric.eball 0 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg ht0] using ht1
  have hs :=
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-(1 / 2) : ℝ))).hasSum_sub hm
  simp only [binomialSeries_apply, sub_zero, List.ofFn_const, List.prod_replicate,
    smul_eq_mul] at hs
  have hcoeff (k : ℕ) :
      Ring.choose (-(1 / 2) : ℝ) k * (-t) ^ k = xi k * t ^ k := by
    rw [ringChoose_neg_half, neg_eq_neg_one_mul t, mul_pow]
    calc
      _ = ((-1 : ℝ) ^ k * (-1) ^ k) * (xi k * t ^ k) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  rw [← sub_eq_add_neg, Real.rpow_neg (sub_nonneg.mpr ht1.le), ← Real.sqrt_eq_rpow,
    ← one_div] at hs
  simpa only [hcoeff] using hs

/-- The even sine moment on a quadrant is the Wallis moment corresponding to `xi k`. -/
theorem integral_sin_pow_even_half_pi (k : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi / 2, Real.sin x ^ (2 * k)) = (Real.pi / 2) * xi k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((Real.pi / 2) * xi k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, integral_sin_pow, ih]
        simp [Nat.cast_mul]
      _ = _ := by
        rw [xi_succ_ratio]
        have hd : (k : ℝ) + 1 ≠ 0 := by positivity
        have hd' : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hd, hd']

/-- The squared coefficients give the complete elliptic integral on a quadrant. -/
theorem xi_sq_tsum_mul_pi_div_two_eq_sin_integral {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (Real.pi / 2) * (∑' k : ℕ, xi k ^ 2 * z ^ k) =
      ∫ x in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - z * Real.sin x ^ 2) := by
  let F (k : ℕ) (x : ℝ) : ℝ := (xi k * z ^ k) * (Real.sin x ^ 2) ^ k
  have hnorm (k : ℕ) (x : ℝ) : ‖F k x‖ ≤ z ^ k := by
    have hpos : 0 ≤ xi k * z ^ k := mul_nonneg (xi_pos k).le (pow_nonneg hz0 k)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F k x from
      mul_nonneg hpos (pow_nonneg (sq_nonneg _) _))]
    calc
      _ ≤ (xi k * z ^ k) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (sq_nonneg _) (Real.sin_sq_le_one x)) hpos
      _ ≤ z ^ k := by
        rw [mul_one]
        exact mul_le_of_le_one_left (pow_nonneg hz0 k) (xi_le_one k)
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := Real.pi / 2) (F := F)
    (f := fun x => 1 / Real.sqrt (1 - z * Real.sin x ^ 2))
    (fun k _ => z ^ k)
    (fun k => (show Continuous (F k) by unfold F; fun_prop).aestronglyMeasurable)
    (fun k => ae_of_all _ fun x _ => hnorm k x)
    (ae_of_all _ fun _ _ => summable_geometric_of_lt_one hz0 hz1)
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ fun x _ => by
      have hx0 : 0 ≤ z * Real.sin x ^ 2 := mul_nonneg hz0 (sq_nonneg _)
      have hx1 : z * Real.sin x ^ 2 < 1 :=
        (mul_le_of_le_one_right hz0 (Real.sin_sq_le_one x)).trans_lt hz1
      simpa only [F, mul_pow, mul_assoc] using xi_hasSum_inv_sqrt hx0 hx1)
  have hterm (k : ℕ) :
      (∫ x in (0 : ℝ)..Real.pi / 2, F k x) = (Real.pi / 2) * (xi k ^ 2 * z ^ k) := by
    simp only [F, ← pow_mul, intervalIntegral.integral_const_mul, integral_sin_pow_even_half_pi]
    ring
  rw [← hsum.tsum_eq]
  simp_rw [hterm, tsum_mul_left]

/-- The quadrant representation and the Euler representation agree, with the
change of variables `s = sin x ^ 2` and its full Jacobian. -/
private theorem twice_sin_integral_eq_elliptic_integral {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    2 * (∫ x in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - z * Real.sin x ^ 2)) =
      ∫ s : ℝ in 0..1, 1 / (Real.sqrt s * Real.sqrt (1 - s) * Real.sqrt (1 - z * s)) := by
  let f (x : ℝ) : ℝ := Real.sin x ^ 2
  let df (x : ℝ) : ℝ := 2 * Real.sin x * Real.cos x
  let g (s : ℝ) : ℝ := 1 / (Real.sqrt s * Real.sqrt (1 - s) * Real.sqrt (1 - z * s))
  have hab : (0 : ℝ) ≤ Real.pi / 2 := Real.pi_div_two_pos.le
  have hsin (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))
  have hcos (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hd (x : ℝ) : HasDerivAt f (df x) x := by
    convert (Real.hasDerivAt_sin x).pow 2 using 1
    simp [df, mul_assoc]
  have hdf_nonneg (x : ℝ) (hx : x ∈ Ioo (min (0 : ℝ) (Real.pi / 2))
      (max 0 (Real.pi / 2))) : 0 ≤ df x := by
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact mul_nonneg (mul_nonneg (by norm_num) (hsin x hx).le) (hcos x hx).le
  have hchange :
      (∫ x in (0 : ℝ)..Real.pi / 2, (g ∘ f) x * df x) = ∫ s : ℝ in 0..1, g s := by
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := g) (show ContinuousOn f [[(0 : ℝ), Real.pi / 2]] from
        (show Continuous f by unfold f; fun_prop).continuousOn) (fun x _ => hd x) hdf_nonneg
    simpa [f] using h
  change 2 * (∫ x in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - z * Real.sin x ^ 2)) =
    ∫ s : ℝ in 0..1, g s
  rw [← hchange, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  have hlast : 0 < Real.sqrt (1 - z * Real.sin x ^ 2) := by
    apply Real.sqrt_pos.2
    exact sub_pos.mpr ((mul_le_of_le_one_right hz0 (Real.sin_sq_le_one x)).trans_lt hz1)
  have hnonneg : -(Real.pi / 2) ≤ x := by linarith [hx.1, Real.pi_pos]
  change 2 * (1 / Real.sqrt (1 - z * Real.sin x ^ 2)) = g (f x) * df x
  simp only [g, f, df, Real.sqrt_sq_eq_abs, abs_of_pos (hsin x hx)]
  rw [← Real.cos_eq_sqrt_one_sub_sin_sq hnonneg hx.2.le]
  field_simp [(hsin x hx).ne', (hcos x hx).ne', hlast.ne']

/-- The generating function of `xi k ^ 2`, multiplied by π, equals the real Euler
integral for the complete elliptic integral at parameter `z`. -/
theorem xi_sq_tsum_mul_pi_eq_elliptic_integral {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.pi * (∑' k : ℕ, xi k ^ 2 * z ^ k) =
      ∫ s : ℝ in 0..1, 1 / (Real.sqrt s * Real.sqrt (1 - s) * Real.sqrt (1 - z * s)) := by
  calc
    _ = 2 * ((Real.pi / 2) * (∑' k : ℕ, xi k ^ 2 * z ^ k)) := by ring
    _ = _ := by
      rw [xi_sq_tsum_mul_pi_div_two_eq_sin_integral hz0 hz1,
        twice_sin_integral_eq_elliptic_integral hz0 hz1]

end Qatlib.Papers.AdversarySrch07.MainResults.EllipticGenerating
