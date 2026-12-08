/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# The finite part of the ordered-search elliptic integral

[ChildsLee2008], Corollary 5, uses the expansion of the complete elliptic integral
at the parameter one. In the variable given by the squared sine, twice that
elliptic integral splits into a logarithmically divergent integral and a remainder
with an integrable limit.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Qatlib.Papers.AdversarySrch07.MainResults.EllipticEndpoint

/-- Twice the complete elliptic integral of the first kind, with parameter `z`
and integration variable equal to the squared sine. -/
def ellipticIntegral (z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, 1 / (√s * √(1 - s) * √(1 - z * s))

/-- The logarithmically divergent part obtained by dropping the first square root. -/
def singularIntegral (z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, 1 / (√(1 - s) * √(1 - z * s))

/-- The regular remainder after cancelling the factor `1 - √s`. -/
def remainderKernel (z s : ℝ) : ℝ :=
  √(1 - s) / (√s * (1 + √s) * √(1 - z * s))

/-- The pointwise limit of the regular remainder away from the integration endpoints. -/
def endpointKernel (s : ℝ) : ℝ := 1 / (√s * (1 + √s))

/-- Domination by an integrable function on the open unit interval suffices since the
endpoints have Lebesgue measure zero. -/
private theorem interval_integrable_of_bound {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hf : Measurable f)
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, ‖f s‖ ≤ g s) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hg ⊢
  exact hg.mono' hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono h)

/-- The inverse square root has an integrable singularity at zero. -/
private theorem interval_integrable_inverse_sqrt :
    IntervalIntegrable (fun s : ℝ => (√s)⁻¹) volume 0 1 := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
    (r := -(1 / 2 : ℝ)) (by norm_num)
  refine interval_integrable_of_bound h (by fun_prop) ?_
  intro s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_eq_rpow,
    Real.rpow_neg hs.1.le]

/-- The endpoint kernel is integrable, including its inverse square-root behavior at zero. -/
theorem interval_integrable_endpoint_kernel :
    IntervalIntegrable endpointKernel volume 0 1 := by
  refine interval_integrable_of_bound interval_integrable_inverse_sqrt (by unfold endpointKernel; fun_prop) ?_
  intro s hs
  have hs0 : 0 < s := hs.1
  rw [Real.norm_eq_abs, endpointKernel, abs_of_nonneg (by positivity), inv_eq_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [Real.sqrt_nonneg s, sq_nonneg (√s)]

/-- The integral of the regular endpoint kernel contributes `2 * log 2`. -/
theorem integral_endpoint_kernel :
    (∫ s in (0 : ℝ)..1, endpointKernel s) = 2 * Real.log 2 := by
  let F (s : ℝ) := 2 * Real.log (1 + √s)
  have hcont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    intro s _
    have hs : ContinuousAt (fun x : ℝ => 1 + √x) s := by fun_prop
    have hl : ContinuousAt (fun x : ℝ => Real.log (1 + √x)) s :=
      hs.log (by positivity)
    exact (continuousAt_const.mul hl).continuousWithinAt
  have hderiv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (endpointKernel s) s := by
    have hs0 : 0 < s := hs.1
    have h := (((hasDerivAt_const s (1 : ℝ)).add (Real.hasDerivAt_sqrt hs0.ne')).log
      (by positivity : 1 + √s ≠ 0)).const_mul 2
    convert h using 1
    simp only [endpointKernel, Pi.add_apply, zero_add]
    field_simp (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    interval_integrable_endpoint_kernel]
  norm_num [F, Real.log_one]

/-- For nonnegative parameters below one, `1 - z*s` stays uniformly positive. -/
private theorem elliptic_denominator_lower {z s : ℝ} (hz : 0 ≤ z) (hs : s ≤ 1) :
    1 - z ≤ 1 - z * s := by
  simpa only [mul_one] using sub_le_sub_left (mul_le_mul_of_nonneg_left hs hz) 1

/-- The singular part remains integrable while the parameter is below one. -/
private theorem interval_integrable_singular_kernel {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    IntervalIntegrable (fun s : ℝ => 1 / (√(1 - s) * √(1 - z * s))) volume 0 1 := by
  have hreverse : IntervalIntegrable (fun s : ℝ => (√(1 - s))⁻¹) volume 0 1 := by
    simpa only [sub_self, sub_zero] using (interval_integrable_inverse_sqrt.comp_sub_left 1).symm
  refine interval_integrable_of_bound (hreverse.mul_const (√(1 - z))⁻¹) (by fun_prop) ?_
  intro s hs
  have hd : 0 < 1 - z := sub_pos.mpr hz1
  have hb := elliptic_denominator_lower hz0 hs.2.le
  have hb0 := hd.trans_le hb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div, mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (by positivity : 0 < √(1 - z * s)) (by positivity : 0 < √(1 - z))).mpr
      (Real.sqrt_le_sqrt hb)) (by positivity)

/-- The singular integral is an elementary logarithmic difference. -/
theorem singular_integral_eq_log {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    singularIntegral z =
      (2 / √z) * Real.log (1 + √z) - (1 / √z) * Real.log (1 - z) := by
  let F (s : ℝ) := (-2 / √z) * Real.log (√z * √(1 - s) + √(1 - z * s))
  have hcont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    intro s hs
    have hb := (sub_pos.mpr hz1).trans_le (elliptic_denominator_lower hz0.le hs.2)
    have hg : ContinuousAt (fun t : ℝ => √z * √(1 - t) + √(1 - z * t)) s := by fun_prop
    have hlog : ContinuousAt (fun t : ℝ => Real.log (√z * √(1 - t) + √(1 - z * t))) s :=
      hg.log (by positivity)
    exact (continuousAt_const.mul hlog).continuousWithinAt
  have hderiv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (1 / (√(1 - s) * √(1 - z * s))) s := by
    have hargr : 0 < 1 - s := sub_pos.mpr hs.2
    have hargs := (sub_pos.mpr hz1).trans_le (elliptic_denominator_lower hz0.le hs.2.le)
    have hl := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).sqrt hargr.ne'
    have hr := ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul z)).sqrt hargs.ne'
    have h := (((hl.const_mul (√z)).add hr).log (by positivity :
      √z * √(1 - s) + √(1 - z * s) ≠ 0)).const_mul (-2 / √z)
    let a := √(1 - s)
    let b := √(1 - z * s)
    let c := √z
    have ha : 0 < a := Real.sqrt_pos.2 hargr
    have hb : 0 < b := Real.sqrt_pos.2 hargs
    have hc : 0 < c := Real.sqrt_pos.2 hz0
    have hsq : c ^ 2 = z := Real.sq_sqrt hz0.le
    have hvalue : c * (-1 / (2 * a)) + (-z) / (2 * b) =
        -c * (c * a + b) / (2 * a * b) := by
      calc
        _ = c * (-1 / (2 * a)) + (-(c ^ 2)) / (2 * b) := by rw [hsq]
        _ = _ := by
          field_simp (disch := positivity)
          ring
    convert h using 1
    · funext t
      simp [F]
    · change 1 / (a * b) = (-2 / c) *
        ((c * ((0 - 1) / (2 * a)) + (0 - z * 1) / (2 * b)) / (c * a + b))
      simp only [zero_sub, mul_one, hvalue]
      field_simp (disch := positivity)
  unfold singularIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    (interval_integrable_singular_kernel hz0.le hz1)]
  simp only [F, sub_self, Real.sqrt_zero, mul_zero, zero_add, mul_one, sub_zero,
    Real.sqrt_one, Real.log_sqrt (sub_nonneg.mpr hz1.le), add_comm (√z) 1]
  ring

/-- The endpoint kernel dominates the regular remainder from below the endpoint. -/
theorem remainder_norm_le_endpoint {z s : ℝ} (hz : z ≤ 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ‖remainderKernel z s‖ ≤ endpointKernel s := by
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hzs : 1 - s ≤ 1 - z * s := by
    simpa only [one_mul] using sub_le_sub_left (mul_le_mul_of_nonneg_right hz hs0.le) 1
  have hzs0 := hs1.trans_le hzs
  rw [remainderKernel, endpointKernel, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    √(1 - s) * (√s * (1 + √s)) ≤ √(1 - z * s) * (√s * (1 + √s)) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hzs) (by positivity)
    _ = _ := by ring

/-- The regular remainder is integrable for parameters up to the endpoint. -/
theorem interval_integrable_remainder {z : ℝ} (hz : z ≤ 1) :
    IntervalIntegrable (remainderKernel z) volume 0 1 :=
  interval_integrable_of_bound interval_integrable_endpoint_kernel
    (by unfold remainderKernel; fun_prop) (fun _ hs => remainder_norm_le_endpoint hz hs)

/-- The pointwise interior limit of the regular part is the integrable endpoint kernel. -/
private theorem remainder_tendsto_endpoint {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun z => remainderKernel z s) (𝓝[<] (1 : ℝ)) (𝓝 (endpointKernel s)) := by
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hvalue : remainderKernel 1 s = endpointKernel s := by
    simp only [remainderKernel, endpointKernel, one_mul]
    field_simp (disch := positivity)
  rw [← hvalue]
  have hc : ContinuousAt (fun z => remainderKernel z s) (1 : ℝ) := by
    unfold remainderKernel
    refine continuousAt_const.div (by fun_prop) ?_
    simp only [one_mul]
    positivity
  exact hc.continuousWithinAt.tendsto

/-- The regular part converges to its endpoint integral by dominated convergence. -/
theorem tendsto_integral_remainder :
    Tendsto (fun z => ∫ s in (0 : ℝ)..1, remainderKernel z s) (𝓝[<] (1 : ℝ))
      (𝓝 (2 * Real.log 2)) := by
  rw [← integral_endpoint_kernel]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence endpointKernel
    (Eventually.of_forall ?_) ?_ ?_ ?_
  · intro z
    exact (show Measurable (remainderKernel z) by unfold remainderKernel; fun_prop).aestronglyMeasurable
  · filter_upwards [(self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ))] with z hz
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      remainder_norm_le_endpoint (mem_Iio.mp hz).le hs
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      interval_integrable_endpoint_kernel
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => remainder_tendsto_endpoint hs

/-- On the open unit interval, subtracting the singular kernel cancels one endpoint factor. -/
private theorem split_elliptic_kernel {z s : ℝ} (hz : z ≤ 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 / (√s * √(1 - s) * √(1 - z * s)) =
      1 / (√(1 - s) * √(1 - z * s)) + remainderKernel z s := by
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hzs : 0 < 1 - z * s := by
    have h := mul_le_mul_of_nonneg_right hz hs0.le
    linarith only [h, hs1]
  let a := √s
  let b := √(1 - s)
  let c := √(1 - z * s)
  have ha : 0 < a := Real.sqrt_pos.2 hs0
  have hb : 0 < b := Real.sqrt_pos.2 hs1
  have hc : 0 < c := Real.sqrt_pos.2 hzs
  have ha2 : a ^ 2 = s := Real.sq_sqrt hs0.le
  have hb2 : b ^ 2 = 1 - s := Real.sq_sqrt hs1.le
  have hcancel : 1 - a = b ^ 2 / (1 + a) := by
    apply (eq_div_iff (by positivity : 1 + a ≠ 0)).2
    nlinarith only [ha2, hb2]
  have hsub : 1 / a - 1 = (1 - a) / a := by
    field_simp (disch := positivity)
  change 1 / (a * b * c) = 1 / (b * c) + b / (a * (1 + a) * c)
  calc
    _ = 1 / (b * c) + (1 / a - 1) * (1 / (b * c)) := by
      field_simp (disch := positivity)
      ring
    _ = _ := by
      rw [hsub, hcancel]
      field_simp (disch := positivity)

/-- The full integral splits into the elementary singular part and the regular remainder. -/
theorem elliptic_integral_eq_singular_add_remainder {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ellipticIntegral z = singularIntegral z + ∫ s in (0 : ℝ)..1, remainderKernel z s := by
  calc
    _ = ∫ s in (0 : ℝ)..1, (1 / (√(1 - s) * √(1 - z * s)) + remainderKernel z s) := by
      unfold ellipticIntegral
      simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ hs =>
        split_elliptic_kernel hz1.le hs)
    _ = _ := intervalIntegral.integral_add
      (interval_integrable_singular_kernel hz0 hz1) (interval_integrable_remainder hz1.le)

/-- Removing the leading logarithm leaves `2 * log 2` in the singular integral. -/
theorem tendsto_singular_integral_add_log :
    Tendsto (fun z => singularIntegral z + Real.log (1 - z)) (𝓝[<] (1 : ℝ))
      (𝓝 (2 * Real.log 2)) := by
  let main (z : ℝ) := (2 / √z) * Real.log (1 + √z)
  let coeff (z : ℝ) := 1 / (√z * (1 + √z))
  let vanish (z : ℝ) := (1 - z) * Real.log (1 - z)
  have hmain : ContinuousAt main (1 : ℝ) := by
    have hdiv : ContinuousAt (fun z : ℝ => 2 / √z) 1 :=
      continuousAt_const.div (by fun_prop) (by simp)
    have harg : ContinuousAt (fun z : ℝ => 1 + √z) 1 := by fun_prop
    exact hdiv.mul (harg.log (by norm_num))
  have hcoeff : ContinuousAt coeff (1 : ℝ) := by
    unfold coeff
    exact continuousAt_const.div (by fun_prop) (by norm_num)
  have hvanish : ContinuousAt vanish (1 : ℝ) := by
    have h : Continuous fun z : ℝ => 1 - z := by fun_prop
    exact (Real.continuous_mul_log.comp h).continuousAt
  have hlim := (hmain.sub (hcoeff.mul hvanish)).continuousWithinAt
    (s := Iio (1 : ℝ)) |>.tendsto
  have hl : Tendsto (fun z => main z - coeff z * vanish z) (𝓝[<] (1 : ℝ))
      (𝓝 (2 * Real.log 2)) := by
    norm_num [main, coeff, vanish, Pi.sub_apply, Pi.mul_apply] at hlim ⊢
    exact hlim
  apply hl.congr'
  have hzpos : ∀ᶠ z in 𝓝[<] (1 : ℝ), (0 : ℝ) < z :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hzpos, (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ))] with z hz0 hz1
  rw [singular_integral_eq_log hz0 (mem_Iio.mp hz1)]
  have hcoef : 1 - 1 / √z = - (1 - z) / (√z * (1 + √z)) := by
    have hsq := Real.sq_sqrt hz0.le
    field_simp (disch := positivity)
    nlinarith only [hsq]
  change (2 / √z) * Real.log (1 + √z) - (1 / (√z * (1 + √z))) *
      ((1 - z) * Real.log (1 - z)) = _
  calc
    _ = main z + (-(1 - z) / (√z * (1 + √z))) * Real.log (1 - z) := by
      dsimp only [main]
      ring
    _ = _ := by rw [← hcoef]; dsimp only [main]; ring

/-- The regularized elliptic integral tends from the left to `log 16`, the constant
in the singular expansion underlying [ChildsLee2008], Corollary 5. -/
theorem tendsto_elliptic_integral_add_log :
    Tendsto (fun z => ellipticIntegral z + Real.log (1 - z)) (𝓝[<] (1 : ℝ))
      (𝓝 (Real.log 16)) := by
  have hlog : 2 * Real.log 2 + 2 * Real.log 2 = Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    ring
  have h := tendsto_singular_integral_add_log.add tendsto_integral_remainder
  rw [hlog] at h
  apply h.congr'
  have hpos : ∀ᶠ z in 𝓝[<] (1 : ℝ), (0 : ℝ) < z :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hpos, (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ))] with z hz0 hz1
  rw [elliptic_integral_eq_singular_add_remainder hz0.le (mem_Iio.mp hz1)]
  abel

end Qatlib.Papers.AdversarySrch07.MainResults.EllipticEndpoint
