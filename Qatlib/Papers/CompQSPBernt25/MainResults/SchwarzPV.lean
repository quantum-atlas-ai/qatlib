/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Residue.TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.BoundaryRootDeflationComp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Principal values of the Schwarz integral on the unit circle

The cutoff is Euclidean distance from the pole, as in Eq. (B.4) of
[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2).
For the canonical complement the logarithm is taken after deflating boundary roots.
-/

@[expose] public section

open Complex Filter MeasureTheory
open scoped Interval NNReal Topology
open Qatlib.Foundations.CbmdAnalysis.Residue.TauCeti.Contour
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- The Schwarz kernel with boundary variable `u` and evaluation point `z`. -/
noncomputable def schwarzKernel (z u : ℂ) : ℂ := (u + z) / (u - z)

/-- The positively oriented unit-circle integrand, including the factor `(z')⁻¹`. -/
noncomputable def schwarzPVIntegrand (z : ℂ) (ρ : ℂ → ℝ) (u : ℂ) : ℂ :=
  schwarzKernel z u * (ρ u : ℂ) / u

/-- The positive parametrization reduces the contour integrand to its angular kernel. -/
private theorem schwarz_pv_angle (z : ℂ) (ρ : ℂ → ℝ) (t : ℝ) :
    schwarzPVIntegrand z ρ (circleMap 0 1 t) * deriv (circleMap 0 1) t =
      (schwarzKernel z (circleMap 0 1 t) * (ρ (circleMap 0 1 t) : ℂ)) * I := by
  rw [schwarzPVIntegrand, deriv_circleMap, ← mul_assoc, div_mul_cancel₀]
  exact circleMap_ne_center (by norm_num : (1 : ℝ) ≠ 0)

/-- Rotating both the pole and the integration point leaves the Schwarz kernel unchanged. -/
private theorem schwarz_kernel_rotate (z u : ℂ) (hz : z ≠ 0) :
    schwarzKernel z (z * u) = schwarzKernel 1 u := by
  unfold schwarzKernel
  rw [show z * u + z = z * (u + 1) by ring,
    show z * u - z = z * (u - 1) by ring, mul_div_mul_left _ _ hz]

/-- The unit-circle Schwarz kernel is odd under reflection about its pole. -/
private theorem schwarz_kernel_reflect (t : ℝ) :
    schwarzKernel 1 (circleMap 0 1 (-t)) = -schwarzKernel 1 (circleMap 0 1 t) := by
  have hi : (circleMap 0 1 t)⁻¹ = circleMap 0 1 (-t) := by
    simpa only [inv_one] using circleMap_zero_inv 1 t
  rw [← hi]
  let u := circleMap 0 1 t
  have hu : u ≠ 0 := circleMap_ne_center (by norm_num : (1 : ℝ) ≠ 0)
  change (u⁻¹ + 1) / (u⁻¹ - 1) = -((u + 1) / (u - 1))
  by_cases he : u = 1
  · simp [he]
  · have hd : u⁻¹ - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => he (by simpa using congrArg (fun v : ℂ => v⁻¹) h)
    field_simp [hu, hd, sub_ne_zero.mpr he]
    ring

/-- Reflection preserves the Euclidean cutoff distance about the rotated pole. -/
private theorem schwarz_cutoff_reflect (z : ℂ) (t : ℝ) :
    ‖z * circleMap 0 1 (-t) - z‖ = ‖z * circleMap 0 1 t - z‖ := by
  have h : circleMap 0 1 (-t)-1 = star (circleMap 0 1 t - 1) := by
    simp only [star_sub, star_one, Complex.star_def, conj_circleMap_zero]
  rw [show z * circleMap 0 1 (-t) - z = z * (circleMap 0 1 (-t) - 1) by ring,
    show z * circleMap 0 1 t - z = z * (circleMap 0 1 t - 1) by ring,
    h, norm_mul, norm_mul, norm_star]

/-- A full turn of a periodic function can be integrated from any starting angle. -/
private theorem periodic_shift_integral (f : ℝ → ℂ) (h : Function.Periodic f (2 * Real.pi))
    (a : ℝ) : (∫ t in (0 : ℝ)..2 * Real.pi, f (t + a)) =
      ∫ t in (0 : ℝ)..2 * Real.pi, f t := by
  rw [intervalIntegral.integral_comp_add_right f]
  simpa [add_comm] using h.intervalIntegral_add_eq a 0

/-- Each truncated constant-density Schwarz integral is zero at a unit-circle pole. -/
private theorem schwarz_truncated_const_zero (z : ℂ) (hz : ‖z‖ = 1) (ε : ℝ) (c : ℝ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      if ‖circleMap 0 1 t - z‖ > ε then
        schwarzPVIntegrand z (fun _ => c) (circleMap 0 1 t) *
          deriv (circleMap 0 1) t else 0) = 0 := by
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  let F (t : ℝ) := if ‖circleMap 0 1 t - z‖ > ε then
    (schwarzKernel z (circleMap 0 1 t) * (c : ℂ)) * I else 0
  simp_rw [schwarz_pv_angle]
  change (∫ t in (0 : ℝ)..2 * Real.pi, F t) = 0
  have hF : Function.Periodic F (2 * Real.pi) := fun t => by
    simp only [F, periodic_circleMap 0 1 t]
  let G (t : ℝ) := if ‖z * circleMap 0 1 t - z‖ > ε then
    (schwarzKernel z (z * circleMap 0 1 t) * (c : ℂ)) * I else 0
  have hshift (t : ℝ) : F (t + Complex.arg z) = G t := by
    have hc : circleMap 0 1 (t + Complex.arg z) = z * circleMap 0 1 t := by
      have he : circleMap 0 1 (Complex.arg z) = z := by
        simpa [circleMap_zero, hz] using Complex.norm_mul_exp_arg_mul_I z
      calc
        _ = circleMap 0 1 (Complex.arg z) * circleMap 0 1 t := by
          rw [circleMap_zero_mul, one_mul, add_comm]
        _ = _ := by rw [he]
    simp only [F, G, hc]
  rw [← periodic_shift_integral F hF (Complex.arg z)]
  simp_rw [hshift]
  have hG : Function.Periodic G (2 * Real.pi) := fun t => by
    simp only [G, periodic_circleMap 0 1 t]
  have hsym : (∫ t in (0 : ℝ)..2 * Real.pi, G t) = ∫ t in -Real.pi..Real.pi, G t := by
    have h := hG.intervalIntegral_add_eq 0 (-Real.pi)
    simpa only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using h
  rw [hsym]
  have hodd (t : ℝ) : G (-t) = -G t := by
    simp only [G, schwarz_cutoff_reflect, schwarz_kernel_rotate z _ hz₀,
      schwarz_kernel_reflect]
    split_ifs <;> simp
  have hs := intervalIntegral.integral_comp_neg G (a := -Real.pi) (b := Real.pi)
  simp_rw [hodd, intervalIntegral.integral_neg, neg_neg] at hs
  exact CharZero.eq_neg_self_iff.mp hs.symm

/-- The angular integrand after subtracting the boundary density at the pole. -/
private noncomputable def regularizedSchwarz (ρ : ℂ → ℝ) (z w : ℂ) (t : ℝ) : ℂ :=
  schwarzKernel w (circleMap 0 1 t) * ((ρ (circleMap 0 1 t) - ρ z : ℝ) : ℂ)

/-- Regularized angular values are measurable even where division is totalized. -/
private theorem regularized_schwarz_measurable {ρ : ℂ → ℝ} (hm : Measurable ρ) (z w : ℂ) :
    Measurable (regularizedSchwarz ρ z w) := by
  unfold regularizedSchwarz schwarzKernel
  fun_prop

/-- A Lipschitz density cancels the reciprocal norm in the Schwarz kernel when the
denominator is at least half the distance to the boundary pole. -/
private theorem regularized_schwarz_bound {ρ : ℂ → ℝ} {C : ℝ≥0} {z w : ℂ}
    (hρ : LipschitzOnWith C ρ (Metric.closedBall 0 1))
    (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1) (t : ℝ)
    (hden : ‖circleMap 0 1 t - z‖ ≤ 2 * ‖circleMap 0 1 t - w‖) :
    ‖regularizedSchwarz ρ z w t‖ ≤ 4 * (C : ℝ) := by
  let u := circleMap (0 : ℂ) 1 t
  have hu : ‖u‖ = 1 := by simp [u]
  have hmemU : u ∈ Metric.closedBall (0 : ℂ) 1 := by simp [hu]
  have hmemZ : z ∈ Metric.closedBall (0 : ℂ) 1 := by simp [hz]
  have hdiff : ‖ρ u - ρ z‖ ≤ (C : ℝ) * ‖u - z‖ := by
    simpa only [dist_eq_norm] using hρ.dist_le_mul u hmemU z hmemZ
  have hnum : ‖u + w‖ ≤ 2 := by
    calc ‖u+w‖ ≤ ‖u‖+‖w‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  change ‖schwarzKernel w u * ((ρ u - ρ z : ℝ) : ℂ)‖ ≤ _
  by_cases he : u = w
  · simp [he, schwarzKernel]
  have hv : 0 < ‖u-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  rw [schwarzKernel, norm_mul, norm_div, Complex.norm_real, ← mul_div_right_comm]
  refine (div_le_iff₀ hv).mpr ?_
  have h := mul_le_mul hnum hdiff (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ 2 * ((C : ℝ) * ‖u-z‖) := h
    _ ≤ 2 * ((C : ℝ) * (2 * ‖u-w‖)) := by gcongr
    _ = _ := by ring

/-- Truncating a bounded regularized Schwarz integrand recovers its ordinary integral. -/
private theorem regularized_schwarz_truncated_limit {ρ : ℂ → ℝ} {C : ℝ≥0} {z : ℂ}
    (hm : Measurable ρ) (hρ : LipschitzOnWith C ρ (Metric.closedBall 0 1))
    (hz : ‖z‖ = 1) :
    Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..2 * Real.pi,
      if ‖circleMap 0 1 t - z‖ > ε then regularizedSchwarz ρ z z t * I else 0)
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..2 * Real.pi, regularizedSchwarz ρ z z t * I)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 4 * (C : ℝ))
  · exact Filter.Eventually.of_forall (fun _ =>
      aestronglyMeasurable_truncated (continuous_circleMap 0 1).aemeasurable
        (((regularized_schwarz_measurable hm z z).mul measurable_const).aestronglyMeasurable))
  · exact Filter.Eventually.of_forall fun _ => .of_forall fun t _ => by
      split_ifs
      · rw [norm_mul, norm_I, mul_one]
        exact regularized_schwarz_bound hρ hz hz.le t (by linarith [norm_nonneg (circleMap 0 1 t-z)])
      · simp
  · exact intervalIntegrable_const
  · apply Filter.Eventually.of_forall
    intro t _
    by_cases he : circleMap 0 1 t = z
    · simp [regularizedSchwarz, he]
    have hε : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < ‖circleMap 0 1 t - z‖ :=
      by filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr (sub_ne_zero.mpr he))] with ε h using h.2
    refine Tendsto.congr' (hε.mono fun ε h => ?_) tendsto_const_nhds
    exact (ite_eq_left h).symm

/-- The full truncated contour integral is integrable for each positive cutoff,
because the denominator is bounded away from zero on its retained portion. -/
private theorem schwarz_truncated_integrable {ρ : ℂ → ℝ} {z : ℂ} {M ε : ℝ}
    (hm : Measurable ρ) (hz : ‖z‖ = 1) (hε : 0 < ε)
    (hM : ∀ u : ℂ, ‖u‖ = 1 → ‖ρ u‖ ≤ M) :
    IntervalIntegrable (fun t => if ‖circleMap 0 1 t - z‖ > ε then
      schwarzPVIntegrand z ρ (circleMap 0 1 t) * deriv (circleMap 0 1) t else 0)
      volume 0 (2 * Real.pi) := by
  have hd : Continuous (fun t => deriv (circleMap 0 1) t) := by
    simp only [deriv_circleMap]
    fun_prop
  have hmeas : Measurable (schwarzPVIntegrand z ρ) := by
    unfold schwarzPVIntegrand schwarzKernel
    fun_prop
  apply intervalIntegrable_truncated_mul_deriv (M := 2 * M / ε)
    (hd.intervalIntegrable _ _)
  · exact aestronglyMeasurable_truncated (continuous_circleMap 0 1).aemeasurable
      (((hmeas.comp (continuous_circleMap 0 1).measurable).mul hd.measurable).aestronglyMeasurable)
  · intro t ht
    let u := circleMap (0 : ℂ) 1 t
    have hu : ‖u‖ = 1 := by simp [u]
    have hadd : ‖u + z‖ ≤ 2 := by
      calc ‖u+z‖ ≤ ‖u‖+‖z‖ := norm_add_le _ _
        _ = 2 := by rw [hu, hz, one_add_one_eq_two]
    change ‖schwarzPVIntegrand z ρ u‖ ≤ _
    rw [schwarzPVIntegrand, schwarzKernel, norm_div, norm_mul, norm_div,
      Complex.norm_real, hu, div_one, ← mul_div_right_comm]
    exact div_le_div₀ (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hM u hu)))
      (mul_le_mul hadd (hM u hu) (norm_nonneg _) (by norm_num)) hε ht.le

/-- For a measurable Lipschitz density, the B.4 Schwarz principal value on the
positively oriented unit circle is the integral of the pole-subtracted angular expression. -/
theorem has_schwarz_principal_value {ρ : ℂ → ℝ} {C : ℝ≥0} {z : ℂ}
    (hm : Measurable ρ) (hρ : LipschitzOnWith C ρ (Metric.closedBall 0 1)) (hz : ‖z‖ = 1) :
    HasCauchyPVAt (circleMap 0 1) 0 (2 * Real.pi) (schwarzPVIntegrand z ρ) z
      (∫ t in (0 : ℝ)..2 * Real.pi,
        (schwarzKernel z (circleMap 0 1 t) * ((ρ (circleMap 0 1 t) - ρ z : ℝ) : ℂ)) * I) := by
  apply HasCauchyPVAt.of_tendsto (regularized_schwarz_truncated_limit hm hρ hz)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
  have hzmem : z ∈ Metric.closedBall (0 : ℂ) 1 := by simp [hz]
  have hbd (u : ℂ) (hu : ‖u‖ = 1) : ‖ρ u‖ ≤ ‖ρ z‖ + 2 * (C : ℝ) := by
    have humem : u ∈ Metric.closedBall (0 : ℂ) 1 := by simp [hu]
    have h := hρ.dist_le_mul u humem z hzmem
    rw [dist_eq_norm, dist_eq_norm] at h
    have hsub : ‖u-z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hu, hz, one_add_one_eq_two])
    have hdiff : ‖ρ u - ρ z‖ ≤ 2 * (C : ℝ) := h.trans (by
      rw [mul_comm (2 : ℝ)]; gcongr)
    have ha := norm_sub_le (ρ u - ρ z) (-ρ z)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ha
    linarith
  have hi := schwarz_truncated_integrable hm hz hε hbd
  have hc := schwarz_truncated_integrable (ρ := fun _ => ρ z)
    measurable_const hz hε (M := ‖ρ z‖) (fun _ _ => le_rfl)
  have hs := schwarz_truncated_integrable (ρ := fun u => ρ u - ρ z)
    (hm.sub measurable_const) hz hε (M := 2 * ‖ρ z‖ + 2 * (C : ℝ)) (fun u hu =>
      (norm_sub_le _ _).trans (by linarith [hbd u hu]))
  refine ⟨hi, ?_⟩
  calc
    _ = (∫ t in (0 : ℝ)..2 * Real.pi,
        (if ‖circleMap 0 1 t - z‖ > ε then
          schwarzPVIntegrand z (fun u => ρ u - ρ z) (circleMap 0 1 t) *
            deriv (circleMap 0 1) t else 0) +
        (if ‖circleMap 0 1 t - z‖ > ε then
          schwarzPVIntegrand z (fun _ => ρ z) (circleMap 0 1 t) *
            deriv (circleMap 0 1) t else 0)) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      split_ifs
      · simp only [schwarz_pv_angle, Complex.ofReal_sub]
        ring
      · simp
    _ = _ := by
      rw [intervalIntegral.integral_add hs hc, schwarz_truncated_const_zero z hz ε (ρ z), add_zero]
      simp only [schwarz_pv_angle, regularizedSchwarz]

/-- On the radial approach the distance to the boundary pole is at most twice the
distance to the interior evaluation point. -/
private theorem radial_schwarz_distance {z u : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖u-z‖ ≤ 2 * ‖u-(r : ℂ)*z‖ := by
  have hstep : ‖z-(r : ℂ)*z‖ = 1-r := by
    rw [show z-(r : ℂ)*z = ((1-r : ℝ) : ℂ)*z by push_cast; ring,
      norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr')]
  have hnorm : ‖(r : ℂ)*z‖ = r := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hrev := norm_sub_norm_le u ((r : ℂ)*z)
  rw [hu, hnorm] at hrev
  have htri := norm_sub_le (u-(r : ℂ)*z) (z-(r : ℂ)*z)
  rw [sub_sub_sub_cancel_right, hstep] at htri
  linarith

/-- The regularized angular integral converges to its unit-circle value along an
interior radius. The bound is independent of the distance to the boundary. -/
private theorem regularized_schwarz_radial_limit {ρ : ℂ → ℝ} {C : ℝ≥0} {z : ℂ}
    (hm : Measurable ρ) (hρ : LipschitzOnWith C ρ (Metric.closedBall 0 1)) (hz : ‖z‖ = 1) :
    Tendsto (fun r : ℝ => ∫ t in (0 : ℝ)..2 * Real.pi, regularizedSchwarz ρ z ((r : ℂ)*z) t)
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..2 * Real.pi, regularizedSchwarz ρ z z t)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 4 * (C : ℝ))
  · exact Filter.Eventually.of_forall (fun r =>
      (regularized_schwarz_measurable hm z ((r : ℂ)*z)).aestronglyMeasurable)
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ)<1)] with r hr
    apply Filter.Eventually.of_forall
    intro t _
    have hw : ‖(r : ℂ)*z‖ ≤ 1 := by
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      exact hr.2.le
    exact regularized_schwarz_bound hρ hz hw t
      (radial_schwarz_distance hz (by simp) hr.1.le hr.2.le)
  · exact intervalIntegrable_const
  · apply Filter.Eventually.of_forall
    intro t _
    by_cases he : circleMap 0 1 t = z
    · simp [regularizedSchwarz, he]
    have hc : ContinuousAt (fun r : ℝ => (r : ℂ)*z) 1 := by fun_prop
    have h : Tendsto (fun r : ℝ => (r : ℂ)*z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ((tendsto_const_nhds.add h).div (tendsto_const_nhds.sub h)
      (sub_ne_zero.mpr he)).mul_const _

/-- On the closed unit disk, the log squared modulus of a nonvanishing polynomial
is Lipschitz in the ordinary Euclidean metric. -/
private theorem polynomial_log_profile_lipschitz (R : Polynomial ℂ)
    (hn : ∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun z : ℂ => Real.log (‖R.eval z‖ ^ 2))
      (Metric.closedBall 0 1) := by
  have hR : ContDiff ℝ 1 (fun z : ℂ => R.eval z) := by
    clear hn
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      fun_prop
  have hS : ContDiff ℝ 1 (fun z : ℂ => Complex.normSq (R.eval z)) := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp hR).mul (Complex.reCLM.contDiff.comp hR)).add
      ((Complex.imCLM.contDiff.comp hR).mul (Complex.imCLM.contDiff.comp hR))
  simp_rw [Complex.normSq_eq_norm_sq] at hS
  have hl : ContDiffOn ℝ 1 (fun z : ℂ => Real.log (‖R.eval z‖ ^ 2)) (Metric.closedBall 0 1) :=
    hS.contDiffOn.log (fun z hz => pow_ne_zero 2 ((norm_pos_iff.mpr (hn z (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz))).ne'))
  exact hl.exists_lipschitzOnWith (by norm_num) (convex_closedBall 0 1) (isCompact_closedBall _ _)

/-- For a fixed interior point the angular Schwarz function has no pole on the contour. -/
private theorem schwarz_kernel_angle_continuous {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous (fun t : ℝ => schwarzKernel w (circleMap 0 1 t)) := by
  unfold schwarzKernel
  exact ((continuous_circleMap 0 1).add continuous_const).div
    ((continuous_circleMap 0 1).sub continuous_const)
    (fun t => sub_ne_zero.mpr (circleMap_ne_mem_ball (by simpa using hw) t))

/-- A positive constant polynomial supplies the constant-density Schwarz contribution. -/
private theorem schwarz_const_density_exp {w : ℂ} (hw : ‖w‖ < 1) (c : ℝ) :
    Complex.exp ((1/(4*Real.pi) : ℝ) •
      (∫ t in (0 : ℝ)..2*Real.pi, schwarzKernel w (circleMap 0 1 t) * (c : ℂ))) =
        Complex.exp ((c : ℂ)/2) := by
  let a := Real.exp (c/2)
  have ha : 0 < a := Real.exp_pos _
  have hp := polynomial_normalized_disk_schwarz (Polynomial.C (a : ℂ))
    (by simpa only [Polynomial.eval_C, Complex.ofReal_re] using ha)
    (by simp)
    (fun u _ => by simpa only [Polynomial.eval_C] using Complex.ofReal_ne_zero.mpr ha.ne') w hw
  have hlog (t : ℝ) :
      Real.log (‖(Polynomial.C (a : ℂ)).eval (Complex.exp (t * I))‖^2) = c := by
    rw [Polynomial.eval_C, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Real.log_pow]
    dsimp only [a]
    rw [Real.log_exp]
    ring
  simp_rw [hlog] at hp
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_exp]
  simpa only [Polynomial.eval_C, schwarzKernel, circleMap_zero, Complex.ofReal_one, one_mul, a]
    using hp.symm

/-- Subtracting the boundary density separates the interior Schwarz exponential
into a regular angular integral and the exponential of half of the boundary density. -/
private theorem polynomial_disk_schwarz_regularized (R : Polynomial ℂ)
    (hRr : 0 < (R.eval 0).re) (hRi : (R.eval 0).im = 0)
    (hn : ∀ u : ℂ, ‖u‖ ≤ 1 → R.eval u ≠ 0) {w : ℂ} (hw : ‖w‖ < 1) (z : ℂ) :
    let ρ (u : ℂ) := Real.log (‖R.eval u‖^2)
    R.eval w = Complex.exp ((1/(4*Real.pi) : ℝ) •
      (∫ t in (0 : ℝ)..2*Real.pi, regularizedSchwarz ρ z w t) + ((ρ z : ℝ) : ℂ)/2) := by
  intro ρ
  have hp : R.eval w = Complex.exp ((1/(4*Real.pi) : ℝ) •
      (∫ t in (0 : ℝ)..2*Real.pi, schwarzKernel w (circleMap 0 1 t) *
        (ρ (circleMap 0 1 t) : ℂ))) := by
    simpa only [ρ, schwarzKernel, circleMap_zero, Complex.ofReal_one, one_mul] using
      polynomial_normalized_disk_schwarz R hRr hRi hn w hw
  have hk := schwarz_kernel_angle_continuous hw
  have hconst : Continuous (fun t : ℝ => schwarzKernel w (circleMap 0 1 t) * (ρ z : ℂ)) :=
    hk.mul continuous_const
  have hρ : Continuous (fun t : ℝ => ρ (circleMap 0 1 t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc : Continuous (fun v : ℝ => ‖R.eval (circleMap 0 1 v)‖^2) :=
      (R.continuous.comp (continuous_circleMap 0 1)).norm.pow _
    have ht : ‖R.eval (circleMap 0 1 t)‖ ≠ 0 :=
      (norm_pos_iff.mpr (hn _ (by simp))).ne'
    have hl : ContinuousAt Real.log (‖R.eval (circleMap 0 1 t)‖ ^ 2) :=
      Real.continuousAt_log (pow_ne_zero 2 ht)
    exact hl.comp (f := fun v : ℝ => ‖R.eval (circleMap 0 1 v)‖^2) (x := t) hc.continuousAt
  have hreg : Continuous (regularizedSchwarz ρ z w) :=
    hk.mul (Complex.continuous_ofReal.comp (hρ.sub continuous_const))
  have hs : (∫ t in (0 : ℝ)..2*Real.pi, schwarzKernel w (circleMap 0 1 t) *
      (ρ (circleMap 0 1 t) : ℂ)) =
        (∫ t in (0 : ℝ)..2*Real.pi, regularizedSchwarz ρ z w t) +
        ∫ t in (0 : ℝ)..2*Real.pi, schwarzKernel w (circleMap 0 1 t) * (ρ z : ℂ) := by
    rw [← intervalIntegral.integral_add (hreg.intervalIntegrable _ _) (hconst.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [regularizedSchwarz, Complex.ofReal_sub]
    ring
  rw [hp, hs, smul_add, Complex.exp_add, schwarz_const_density_exp hw, ← Complex.exp_add]

/-- Eq. (1.4b) for a normalized quotient with no zeros in the closed unit disk.
The exponential contains the B.4 distance-truncated principal value plus half
the boundary logarithm. -/
theorem polynomial_normalized_circle_schwarz_pv (R : Polynomial ℂ)
    (hRr : 0 < (R.eval 0).re) (hRi : (R.eval 0).im = 0)
    (hn : ∀ u : ℂ, ‖u‖ ≤ 1 → R.eval u ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    let ρ (u : ℂ) := Real.log (‖R.eval u‖^2)
    R.eval z = Complex.exp
      ((1/(4*(Real.pi : ℂ)*I)) *
        cauchyPVAt (circleMap 0 1) 0 (2*Real.pi) (schwarzPVIntegrand z ρ) z +
        ((ρ z : ℝ) : ℂ)/2) := by
  intro ρ
  have hm : Measurable ρ := Real.measurable_log.comp (R.continuous.norm.pow 2).measurable
  obtain ⟨C, hLip⟩ := polynomial_log_profile_lipschitz R hn
  have hpv := (has_schwarz_principal_value hm hLip hz).cauchyPVAt_eq
  change cauchyPVAt (circleMap 0 1) 0 (2*Real.pi) (schwarzPVIntegrand z ρ) z =
    (∫ t in (0 : ℝ)..2*Real.pi, regularizedSchwarz ρ z z t * I) at hpv
  rw [intervalIntegral.integral_mul_const] at hpv
  rw [hpv]
  have hscale (x : ℂ) : (1/(4*(Real.pi : ℂ)*I))*(x*I) = (1/(4*Real.pi) : ℝ) • x := by
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hscale]
  have hc : ContinuousAt (fun r : ℝ => (r : ℂ)*z) 1 := by fun_prop
  have hr : Tendsto (fun r : ℝ => (r : ℂ)*z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hJ := regularized_schwarz_radial_limit hm hLip hz
  have hJscaled : Tendsto
      (fun r : ℝ => (1/(4*Real.pi) : ℝ) •
        (∫ t in (0 : ℝ)..2 * Real.pi, regularizedSchwarz ρ z ((r : ℂ)*z) t) +
        ((ρ z : ℝ) : ℂ)/2)
      (𝓝[<] 1) (𝓝 ((1/(4*Real.pi) : ℝ) •
        (∫ t in (0 : ℝ)..2 * Real.pi, regularizedSchwarz ρ z z t) +
        ((ρ z : ℝ) : ℂ)/2)) :=
    (tendsto_const_nhds.smul hJ).add_const _
  have hJexp := Complex.continuous_exp.continuousAt.tendsto.comp hJscaled
  refine tendsto_nhds_unique (R.continuous.continuousAt.tendsto.comp hr) (hJexp.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ)<1)] with r hr
  have hw : ‖(r : ℂ)*z‖ < 1 := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  exact (polynomial_disk_schwarz_regularized R hRr hRi hn hw z).symm

/-- The canonical complement satisfies Eq. (1.4b) on the unit circle. The density
uses the continuous positive extension of the deflated profile at boundary zeros,
and the prefactor is the normalized root factor `ζ · Q₀`. -/
theorem boundary_complement_schwarz_pv (P Q : Polynomial ℂ) (d : ℕ)
    (hc : BoundaryCanonical P Q d) (hQ : Q ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    let ρ (u : ℂ) := Real.log (boundaryComplementProfile Q u)
    Q.eval z = boundaryComplementQuotientPhase Q * (boundaryComplementFactor Q).eval z *
      Complex.exp ((1/(4*(Real.pi : ℂ)*I)) *
        cauchyPVAt (circleMap 0 1) 0 (2*Real.pi) (schwarzPVIntegrand z ρ) z +
        ((ρ z : ℝ) : ℂ)/2) := by
  intro ρ
  obtain ⟨_, _, hf, _, _, hr, hi, hn, _⟩ := boundaryRootDeflation P Q d hc hQ
  have he := polynomial_normalized_circle_schwarz_pv (boundaryComplementNormalizedQuotient Q)
    hr hi hn hz
  calc
    Q.eval z = boundaryComplementQuotientPhase Q * (boundaryComplementFactor Q).eval z *
        (boundaryComplementNormalizedQuotient Q).eval z := by
      simpa only [Polynomial.eval_mul, Polynomial.eval_C] using
        congrArg (fun A : Polynomial ℂ => A.eval z) hf
    _ = _ := by rw [he]; rfl

/-- A distance cutoff meets the unit circle in at most two geometric points, so
its equality set has zero measure in the angular parameter. -/
private theorem unit_circle_cutoff_boundary_ae {z : ℂ} (hz : ‖z‖ = 1) (ε : ℝ) :
    ∀ᵐ t : ℝ ∂volume, ‖circleMap 0 1 t - z‖ ≠ ε := by
  let c := 1 - ε ^ 2 / 2
  let a := Real.sqrt (1 - c ^ 2)
  let S : Set ℂ := {(⟨c,a⟩ : ℂ)*z, (⟨c,-a⟩ : ℂ)*z}
  have hcS : S.Countable := Set.Countable.insert _ (Set.countable_singleton _)
  have hzero := (hcS.preimage_circleMap 0 (R := 1) (by norm_num)).measure_zero
    (volume : Measure ℝ)
  apply ae_iff.mpr
  apply measure_mono_null _ hzero
  intro t ht
  have hε : ‖circleMap 0 1 t - z‖ = ε := not_not.mp ht
  let u := circleMap (0 : ℂ) 1 t
  let v := u * star z
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hv : ‖v‖ = 1 := by simp [v, u, hz]
  have hvε : ‖v-1‖ = ε := by
    rw [show v-1 = (u-z)*star z by rw [sub_mul, hzz],
      norm_mul, norm_star, hz, mul_one]
    exact hε
  have h1 : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hv, one_pow]
  have h2 : Complex.normSq (v-1) = ε^2 := by rw [Complex.normSq_eq_norm_sq, hvε]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero] at h1 h2
  have hx : v.re = c := by dsimp [c]; nlinarith
  have hy : v.im ^ 2 = 1 - c^2 := by rw [← hx]; nlinarith
  have ha : a^2 = 1-c^2 := Real.sq_sqrt (hy ▸ sq_nonneg v.im)
  have hy' : v.im = a ∨ v.im = -a := sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans ha.symm)
  have hvz : v*z = u := by
    change (u * star z) * z = u
    calc
      _ = u * (z * star z) := by ring
      _ = u := by rw [hzz, mul_one]
  change u ∈ S
  rcases hy' with hy' | hy'
  · exact Set.mem_insert_iff.mpr (Or.inl
      (hvz.symm.trans (congrArg (fun w : ℂ => w*z) (Complex.ext hx hy'))))
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr
      (hvz.symm.trans (congrArg (fun w : ℂ => w*z) (Complex.ext hx hy')))))

/-- Removing the open ball as printed in Eq. (B.4) gives the same cutoff integral
as the library's strict distance test on the unit-circle contour. -/
theorem unit_circle_open_ball_cutoff_eq {z : ℂ} (hz : ‖z‖ = 1) (ε : ℝ) (f : ℂ → ℂ) :
    (∫ t in (0 : ℝ)..2*Real.pi, if ε ≤ ‖circleMap 0 1 t-z‖ then
      f (circleMap 0 1 t) * deriv (circleMap 0 1) t else 0) =
    ∫ t in (0 : ℝ)..2*Real.pi, if ε < ‖circleMap 0 1 t-z‖ then
      f (circleMap 0 1 t) * deriv (circleMap 0 1) t else 0 := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [unit_circle_cutoff_boundary_ae hz ε] with t ht _
  by_cases he : ε < ‖circleMap 0 1 t-z‖
  · simp [he, he.le]
  · have hn : ¬ ε ≤ ‖circleMap 0 1 t-z‖ := fun h => ht (eq_of_le_of_not_lt h he).symm
    simp [he, hn]

/-- The deflated canonical logarithm has an actual Cauchy principal value at every
point of the unit circle, including a zero of the boundary root factor. -/
theorem boundary_complement_schwarz_pv_exists (P Q : Polynomial ℂ) (d : ℕ)
    (hc : BoundaryCanonical P Q d) (hQ : Q ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    let ρ (u : ℂ) := Real.log (boundaryComplementProfile Q u)
    CauchyPVExistsAt (circleMap 0 1) 0 (2*Real.pi) (schwarzPVIntegrand z ρ) z := by
  intro ρ
  obtain ⟨_, _, _, _, _, _, _, hn, _⟩ := boundaryRootDeflation P Q d hc hQ
  let R := boundaryComplementNormalizedQuotient Q
  have hm : Measurable ρ := Real.measurable_log.comp (R.continuous.norm.pow 2).measurable
  obtain ⟨C, hLip⟩ := polynomial_log_profile_lipschitz R hn
  exact CauchyPVExistsAt.intro (has_schwarz_principal_value hm hLip hz)

end Qatlib.Papers.CompQSPBernt25.MainResults
