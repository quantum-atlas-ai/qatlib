/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Qatlib Contributors

Adapted from https://github.com/TauCetiProject/TauCeti@3780371c
-/

module

public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Residue.TauCeti.CBMDCompat

public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Residue.TauCeti.Analysis.Contour.Winding.Number.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Residue.TauCeti.Analysis.Contour.Curve.Distance
public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Residue.TauCeti.Analysis.Contour.Winding.Number.Reverse

@[expose] public section

/-!
# Continuity of winding numbers off a curve

Proves continuity of `windingNumber` in the reference point away from a continuous curve. The
hypotheses use either an interval-integrable derivative or an interval-integrable logarithmic
derivative at the point.

These continuity tools support the contour analysis associated with [WangEtAl2026].

## Main statements

* `continuousAt_windingNumber_of_avoidance`: The winding number is continuous at an avoided
  point when the curve is continuous and its logarithmic derivative about that point is interval
  integrable.

## References

* [Wang et al., 2026][WangEtAl2026]
-/

namespace Qatlib.Foundations.CbmdAnalysis.Residue

section

open Complex MeasureTheory Set

open scoped Interval

namespace TauCeti.Contour

/-- For ordered endpoints, the winding number is continuous at an avoided point when the curve
is continuous and its derivative is interval integrable. -/
private theorem continuousAt_windingNumber_of_avoidance_of_le {γ : ℝ → ℂ} {w₀ : ℂ} {a b : ℝ}
    (hab : a ≤ b) (hγ_cont : ContinuousOn γ (Icc a b)) (h_avoid : ∀ t ∈ Icc a b, γ t ≠ w₀)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b) :
    ContinuousAt (fun w ↦ windingNumber γ a b w) w₀ := by
  obtain ⟨ε, hε_pos, h_dist_lb⟩ := exists_ball_dist_curve_lower_bound
    (by rw [Set.uIcc_of_le hab]; exact hγ_cont) (by rw [Set.uIcc_of_le hab]; exact h_avoid)
  rw [Set.uIcc_of_le hab] at h_dist_lb
  set F : ℂ → ℝ → ℂ := fun w t ↦ (γ t - w)⁻¹ * deriv γ t with hF_def
  have h_ne : ∀ w ∈ Metric.ball w₀ ε, ∀ t ∈ Icc a b, γ t - w ≠ 0 := fun w hw t ht ↦
    norm_pos_iff.mp (lt_of_lt_of_le hε_pos (h_dist_lb w hw t ht))
  have h_meas : ∀ w ∈ Metric.ball w₀ ε,
      AEStronglyMeasurable (F w) (volume.restrict (Ι a b)) := by
    intro w hw
    rw [Set.uIoc_of_le hab]
    refine AEStronglyMeasurable.mul ?_ (aestronglyMeasurable_deriv γ _)
    exact (((hγ_cont.sub continuousOn_const).inv₀ (h_ne w hw)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ w ∈ Metric.ball w₀ ε, ∀ t ∈ Icc a b, ‖F w t‖ ≤ ε⁻¹ * ‖deriv γ t‖ := by
    intro w hw t ht
    rw [hF_def, norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε_pos (h_dist_lb w hw t ht)) (norm_nonneg _)
  have h_eq_nbhd : (fun w ↦ windingNumber γ a b w) =ᶠ[nhds w₀]
      fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, F w t := by
    filter_upwards [Metric.ball_mem_nhds w₀ hε_pos] with w hw
    have hcont' : ContinuousOn γ (Set.uIcc a b) := by rw [Set.uIcc_of_le hab]; exact hγ_cont
    have hoff' : ∀ t ∈ Set.uIcc a b, γ t ≠ w := by
      rw [Set.uIcc_of_le hab]; exact fun t ht ↦ sub_ne_zero.mp (h_ne w hw t ht)
    exact windingNumber_eq_integral_of_avoidance hcont' hoff'
      (intervalIntegrable_inv_sub_mul_deriv hcont' hoff' hderiv_int)
  refine ContinuousAt.congr ?_ h_eq_nbhd.symm
  refine ContinuousAt.mul continuousAt_const ?_
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun t ↦ ε⁻¹ * ‖deriv γ t‖)
    ?_ ?_ (hderiv_int.norm.const_mul ε⁻¹) ?_
  · filter_upwards [Metric.ball_mem_nhds w₀ hε_pos] with w hw using h_meas w hw
  · filter_upwards [Metric.ball_mem_nhds w₀ hε_pos] with w hw
    refine ae_of_all _ fun t htI ↦ ?_
    rw [Set.uIoc_of_le hab] at htI
    exact h_bound w hw t (Ioc_subset_Icc_self htI)
  · refine ae_of_all _ fun t htI ↦ ?_
    rw [Set.uIoc_of_le hab] at htI
    have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self htI
    exact (((continuous_const.sub continuous_id).continuousAt).inv₀
      (h_ne w₀ (Metric.mem_ball_self hε_pos) t ht_Icc)).mul continuousAt_const

/-- The winding number is continuous at an avoided point when the curve is continuous and its
logarithmic derivative about that point is interval integrable. -/
theorem continuousAt_windingNumber_of_avoidance {γ : ℝ → ℂ} {w₀ : ℂ} {a b : ℝ}
    (hγ_cont : ContinuousOn γ (Set.uIcc a b)) (h_avoid : ∀ t ∈ Set.uIcc a b, γ t ≠ w₀)
    (h_int : IntervalIntegrable (fun t ↦ (γ t - w₀)⁻¹ * deriv γ t) volume a b) :
    ContinuousAt (fun w ↦ windingNumber γ a b w) w₀ := by
  have hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b := by
    have hmul : IntervalIntegrable
        (fun t ↦ (γ t - w₀)⁻¹ * deriv γ t * (γ t - w₀)) volume a b :=
      h_int.mul_continuousOn (hγ_cont.sub continuousOn_const)
    refine hmul.congr (fun t ht ↦ ?_)
    have hne : γ t - w₀ ≠ 0 := sub_ne_zero.mpr (h_avoid t (uIoc_subset_uIcc ht))
    rw [mul_right_comm, inv_mul_cancel₀ hne, one_mul]
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hγ_cont h_avoid
    exact continuousAt_windingNumber_of_avoidance_of_le hab hγ_cont h_avoid hderiv_int
  · rw [Set.uIcc_of_ge hba] at hγ_cont h_avoid
    have hcore :=
      continuousAt_windingNumber_of_avoidance_of_le hba hγ_cont h_avoid hderiv_int.symm
    obtain ⟨ε, hε_pos, h_dist_lb⟩ := exists_ball_dist_curve_lower_bound
      (by rw [Set.uIcc_of_le hba]; exact hγ_cont) (by rw [Set.uIcc_of_le hba]; exact h_avoid)
    rw [Set.uIcc_of_le hba] at h_dist_lb
    have h_eq : (fun w ↦ windingNumber γ a b w) =ᶠ[nhds w₀] fun w ↦ -windingNumber γ b a w := by
      filter_upwards [Metric.ball_mem_nhds w₀ hε_pos] with w hw
      have h_ne : ∀ t ∈ Icc b a, γ t - w ≠ 0 := fun t ht ↦
        norm_pos_iff.mp (lt_of_lt_of_le hε_pos (h_dist_lb w hw t ht))
      have hcont_u : ContinuousOn γ (Set.uIcc b a) := by rw [Set.uIcc_of_le hba]; exact hγ_cont
      have havoid_u : ∀ t ∈ Set.uIcc b a, γ t ≠ w := by
        rw [Set.uIcc_of_le hba]; exact fun t ht ↦ sub_ne_zero.mp (h_ne t ht)
      have hintg := intervalIntegrable_inv_sub_mul_deriv hcont_u havoid_u hderiv_int.symm
      exact windingNumber_symm (cauchyPVExistsAt_of_avoidance hcont_u havoid_u hintg)
    exact hcore.neg.congr h_eq.symm

end TauCeti.Contour

end
end Qatlib.Foundations.CbmdAnalysis.Residue
