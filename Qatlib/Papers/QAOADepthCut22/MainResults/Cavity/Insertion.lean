/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Characteristic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First-order response at the marked edge

The insertion has one extra coupling factor. Differentiate the
characteristic function once and use its derivative at the origin.
Only the first and second moments are used.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open MeasureTheory Filter Topology Definitions
open scoped ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The expected single-edge phase with the energy insertion. -/
def insertion (μ : Measure ℝ) (t : ℝ) :=
  ∫ y, (y:ℂ) * Complex.exp ((t:ℂ) * y * Complex.I) ∂μ

/-- The marked factor is evaluated at scale 1/√n and multiplied by √n. -/
def rescale (μ : Measure ℝ) (n : ℕ) (x : ℝ) :=
  (Real.sqrt n : ℂ) * insertion μ (x / Real.sqrt n)

omit [IsProbabilityMeasure μ] in
/-- The centered law contributes no bias at zero phase. -/
theorem insertion_zero (h₀ : ∫ y, y ∂μ = 0) : insertion μ 0 = 0 := by
  simp [insertion]
  rw [integral_complex_ofReal (f := fun y : ℝ => y),h₀,Complex.ofReal_zero]

/-- A unit second moment makes the derivative of the insertion equal to i. -/
theorem insertion_derivative (h₁ : ∫ y, y^2 ∂μ = 1) :
    HasDerivAt (insertion μ) Complex.I 0 := by
  have h₂ : MemLp id ((2:ℕ):ℝ≥0∞) μ := by simpa using second_moment h₁
  have h : ContDiff ℝ 2 (charFun μ) := by simpa using contDiff_charFun h₂
  have hd := (h.deriv' (n := 1)).differentiable one_ne_zero 0
  have he : deriv (deriv (charFun μ)) 0 = -1 := by
    have ht := iteratedDeriv_charFun_zero h₂
    rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at ht
    simpa only [Nat.reduceAdd,h₁,Complex.I_sq,Complex.ofReal_one,mul_one] using ht
  have hx : insertion μ = fun t => -Complex.I * deriv (charFun μ) t := by
    funext t
    have h₀ : MemLp id ((1:ℕ):ℝ≥0∞) μ := h₂.mono_exponent (by norm_num)
    rw [← iteratedDeriv_one,iteratedDeriv_charFun h₀,pow_one]
    simp only [pow_one,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,insertion]
  have hs := hd.hasDerivAt.const_mul (-Complex.I)
  rw [he,neg_mul_neg,mul_one] at hs
  rw [hx]
  exact hs

/-- At population scale the response tends to i times the edge angle. -/
theorem rescale_limit (h₀ : ∫ y, y ∂μ = 0) (h₁ : ∫ y, y^2 ∂μ = 1) (x : ℝ) :
    Tendsto (fun n => rescale μ n x) atTop (𝓝 (Complex.I * (x:ℂ))) := by
  by_cases hx : x = 0
  · subst x
    simp [rescale,insertion_zero h₀]
  have ht : Tendsto (fun n : ℕ => x / Real.sqrt n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_ne_zero hx (by positivity)
  have he := ((insertion_derivative h₁).tendsto_slope_zero.comp ht).mul_const (x:ℂ)
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,zero_add,insertion_zero h₀,sub_zero,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_div,rescale,inv_div]
  have hne := Complex.ofReal_ne_zero.mpr hx
  field_simp

/-- The analytic limit with the exact ordinary and marked integrals. -/
theorem integral_limit {p : ℕ} (β γ : Fin p → ℝ)
    (h₀ : ∫ y, y ∂μ = 0) (h₁ : ∫ y, y^2 ∂μ = 1) :
    Tendsto (fun n => energyDensity β γ n (ordinary μ n) (rescale μ n))
      atTop (𝓝 (nuPInf β γ)) :=
  energyDensity_limit β (ordinary_regular γ h₀ h₁) (rescale_limit h₀ h₁)

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
