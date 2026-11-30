/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A shifted Chebyshev filter for a positive spectral gap

The polynomial in [AkhalwayaEtAl2025], Lemma 4.2
([arXiv v3](https://arxiv.org/html/2408.16934v3#S4.SS3)), is one at zero and small on
the positive spectral interval.
The affine substitution sends the interval to the unit interval. The denominator
grows as a hyperbolic cosine outside that interval.
-/

open Polynomial Polynomial.Chebyshev

namespace Qatlib.Papers.BettiNumber25

/-- The polynomial in Equation (7), with spectral gap delta and degree parameter d. -/
noncomputable def chebyshevGapFilter (d : ℕ) (delta : ℝ) : Polynomial ℝ :=
  (T ℝ (d : ℤ)).comp ((1 - X) * Polynomial.C ((1 - delta)⁻¹)) *
    Polynomial.C (((T ℝ (d : ℤ)).eval (1 / (1 - delta)))⁻¹)

/-- Evaluation gives the shifted Chebyshev ratio. -/
theorem eval_chebyshev_gap_filter (d : ℕ) (delta x : ℝ) :
    (chebyshevGapFilter d delta).eval x =
      (T ℝ (d : ℤ)).eval ((1 - x) / (1 - delta)) /
        (T ℝ (d : ℤ)).eval (1 / (1 - delta)) := by
  simp [chebyshevGapFilter, div_eq_mul_inv]

/-- The hyperbolic angle of the denominator is at least the square root of the gap. -/
private theorem sqrt_le_gap_angle {delta : ℝ} (hd0 : 0 < delta) (hd1 : delta < 1) :
    Real.sqrt delta ≤ Real.arcosh (1 / (1 - delta)) := by
  let t := Real.sqrt delta
  have hδ : 0 < 1 - delta := sub_pos.mpr hd1
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = delta := Real.sq_sqrt hd0.le
  have ht1 : t < 1 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht0 zero_le_one)]
  have hm : 0 < 1 - t := sub_pos.mpr ht1
  have hx : 1 ≤ 1 / (1 - delta) := by
    rw [le_div_iff₀ hδ]
    linarith
  have hsq : (t / (1 - delta)) ^ 2 ≤ (1 / (1 - delta)) ^ 2 - 1 := by
    field_simp [ne_of_gt hδ]
    nlinarith [mul_nonneg hd0.le (sub_nonneg.mpr hd1.le)]
  have hs : t / (1 - delta) ≤ Real.sqrt ((1 / (1 - delta)) ^ 2 - 1) := by
    exact Real.le_sqrt_of_sq_le hsq
  have heq : 1 / (1 - delta) + t / (1 - delta) = (1 - t)⁻¹ := by
    field_simp [ne_of_gt hδ, ne_of_gt hm]
    nlinarith
  have hexp : Real.exp t ≤ (1 - t)⁻¹ := by
    apply (Real.le_log_iff_exp_le (inv_pos.mpr hm)).mp
    rw [Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hm]
  apply Real.exp_le_exp.mp
  calc
    Real.exp t ≤ (1 - t)⁻¹ := hexp
    _ = 1 / (1 - delta) + t / (1 - delta) := heq.symm
    _ ≤ 1 / (1 - delta) + Real.sqrt ((1 / (1 - delta)) ^ 2 - 1) :=
      add_le_add le_rfl hs
    _ = Real.exp (Real.arcosh (1 / (1 - delta))) := (Real.exp_arcosh hx).symm

/-- The shifted polynomial is one at zero and strictly smaller than epsilon in
absolute value on the positive spectral interval at the degree in Lemma 4.2. -/
theorem chebyshev_gap_filter_bound {delta epsilon : ℝ} {d : ℕ}
    (hd0 : 0 < delta) (hd1 : delta < 1) (he : 0 < epsilon)
    (degree : Real.log (2 / epsilon) ≤ (d : ℝ) * Real.sqrt delta) :
    (chebyshevGapFilter d delta).eval 0 = 1 ∧
      ∀ x ∈ Set.Icc delta 1, |(chebyshevGapFilter d delta).eval x| < epsilon := by
  have hg : 0 < 1 - delta := sub_pos.mpr hd1
  have hx : 1 ≤ 1 / (1 - delta) := by
    rw [le_div_iff₀ hg]
    linarith
  let angle := Real.arcosh (1 / (1 - delta))
  let denom := (T ℝ (d : ℤ)).eval (1 / (1 - delta))
  have hcosh : denom = Real.cosh ((d : ℝ) * angle) := by
    calc
      denom = (T ℝ (d : ℤ)).eval (Real.cosh angle) :=
        congrArg (fun x => (T ℝ (d : ℤ)).eval x) (Real.cosh_arcosh hx).symm
      _ = _ := by
        simpa only [Int.cast_natCast] using Polynomial.Chebyshev.T_real_cosh angle (d : ℤ)
  have hlog : Real.log (2 / epsilon) ≤ (d : ℝ) * angle :=
    degree.trans (mul_le_mul_of_nonneg_left (sqrt_le_gap_angle hd0 hd1) (by positivity))
  have hlarge : 2 / epsilon ≤ Real.exp ((d : ℝ) * angle) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog
  have hden : 1 / epsilon < denom := by
    rw [hcosh, Real.cosh_eq]
    have hrel : 2 / epsilon = 2 * (1 / epsilon) := by ring
    linarith [Real.exp_pos (-((d : ℝ) * angle))]
  have hpos : 0 < denom := (by positivity : 0 < 1 / epsilon).trans hden
  constructor
  · rw [eval_chebyshev_gap_filter]
    simpa [denom] using div_self hpos.ne'
  · intro x hx
    have hs0 : 0 ≤ (1 - x) / (1 - delta) := div_nonneg (sub_nonneg.mpr hx.2) hg.le
    have hs1 : (1 - x) / (1 - delta) ≤ 1 := by
      rw [div_le_iff₀ hg]
      linarith [hx.1]
    have hn := abs_eval_T_real_le_one (d : ℤ) (show |(1 - x) / (1 - delta)| ≤ 1 by
      rwa [abs_of_nonneg hs0])
    rw [eval_chebyshev_gap_filter, abs_div]
    change |(T ℝ (d : ℤ)).eval ((1 - x) / (1 - delta))| / |denom| < epsilon
    rw [abs_of_pos hpos]
    apply (div_lt_iff₀ hpos).mpr
    exact hn.trans_lt (by simpa [mul_comm] using (div_lt_iff₀ he).mp hden)

end Qatlib.Papers.BettiNumber25
