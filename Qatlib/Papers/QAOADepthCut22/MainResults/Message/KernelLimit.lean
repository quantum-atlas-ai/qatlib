/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite-message limits for regular trees and hypertrees

The large-degree arguments in Sections 4.2 and 8.5 of
arXiv:2110.14206v3 use complex weights which depend on the degree.
Their exact normalization removes the leading term of the cosine
expansion. No positivity of the weights or rate of convergence to
their limits is needed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Filter Topology

/-- The rescaled sine converges even when the phase vanishes. -/
theorem sine_kernel_limit (x : ℝ) :
    Tendsto (fun D : ℕ => Real.sqrt D * Real.sin (x / Real.sqrt D)) atTop (𝓝 x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hu : Tendsto (fun D : ℕ => x / Real.sqrt D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hv := ((Real.continuous_sinc.tendsto _).comp hu).const_mul x
  rw [Real.sinc_zero,mul_one] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with D hD
  have hr : Real.sqrt (D:ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  rw [Real.sinc_of_ne_zero (div_ne_zero hx hr)]
  field_simp

/-- Complex form with the degree scale kept separate from the sine. -/
theorem sine_kernel_limit_complex (x : ℝ) :
    Tendsto (fun D : ℕ => (Real.sqrt D : ℂ) * (Real.sin (x / Real.sqrt D) : ℂ))
      atTop (𝓝 (x : ℂ)) := by
  simpa only [Function.comp_def,Complex.ofReal_mul] using
    (Complex.continuous_ofReal.tendsto _).comp (sine_kernel_limit x)

/-- A double-angle identity gives the scaled cosine difference without
dividing by the phase or requiring nonzero finite coefficients. -/
theorem cosine_difference (x : ℝ) :
    Tendsto (fun D : ℕ => (D : ℂ) * ((Real.cos (x / Real.sqrt D) : ℂ) - 1))
      atTop (𝓝 (-(1/2 : ℂ) * (x:ℂ)^2)) := by
  have h := ((sine_kernel_limit_complex (x/2)).pow 2).const_mul (-2:ℂ)
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,
    show (-2:ℂ) * ((x:ℂ)/2)^2 = -(1/2:ℂ) * (x:ℂ)^2 by ring] at h
  apply h.congr
  intro D
  have hc : Real.cos (x / Real.sqrt D) = 1 - 2 * Real.sin (x/2 / Real.sqrt D)^2 := by
    rw [← Real.cos_two_mul_eq_one_sub]
    congr 1
    ring
  have hs : (Real.sqrt D : ℂ)^2 = (D:ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg D)
  simp only [hc,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_pow,mul_pow,hs]
  ring

/-- For a normalized triangular array of complex weights, the degree-th
power of the cosine average tends to the exponential of its negative
half second moment. -/
theorem cosine_kernel_limit {ι : Type*} [Fintype ι]
    (w : ℕ → ι → ℂ) (z : ι → ℂ) (x : ι → ℝ)
    (hw : ∀ i, Tendsto (fun D => w D i) atTop (𝓝 (z i)))
    (hm : ∀ D, ∑ i, w D i = 1) :
    Tendsto (fun D : ℕ => (∑ i, w D i * (Real.cos (x i / Real.sqrt D) : ℂ)) ^ D)
      atTop (𝓝 (Complex.exp (-(1/2 : ℂ) * ∑ i, z i * (x i : ℂ)^2))) := by
  let g (D : ℕ) := (∑ i, w D i * (Real.cos (x i / Real.sqrt D) : ℂ)) - 1
  have h : Tendsto (fun D : ℕ => (D:ℂ) * g D) atTop
      (𝓝 (-(1/2:ℂ) * ∑ i, z i * (x i:ℂ)^2)) := by
    rw [Finset.mul_sum]
    have hs : Tendsto (fun D : ℕ => ∑ i, w D i *
          ((D:ℂ) * ((Real.cos (x i / Real.sqrt D):ℂ) - 1))) atTop
        (𝓝 (∑ i, z i * (-(1/2:ℂ) * (x i:ℂ)^2))) :=
      tendsto_finsetSum _ (fun i _ => (hw i).mul (cosine_difference _))
    simp_rw [mul_left_comm (z _) (-(1/2:ℂ))] at hs
    apply hs.congr
    intro D
    dsimp only [g]
    conv_rhs => rw [← hm D, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  apply (Complex.tendsto_one_add_pow_exp_of_tendsto h).congr
  intro D
  simp [g]

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
