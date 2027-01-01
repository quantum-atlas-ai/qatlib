/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.RadialIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The logarithmic annulus integral and its bounded remainder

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
variable {k : ℝ}

/-- The unit of inverse length is at most the chosen outer radius. -/
theorem inverse_le_quarter (h : 4 ≤ k) : k⁻¹ ≤ 1/4 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) h

/-- The logarithmic radial density is nonsingular on this annulus. -/
theorem logKernel_integrable (p : ℕ) (hk : 0 < k) :
    IntegrableOn (logKernel p) (Set.Ioc k⁻¹ (1/4)) := by
  have h : ContinuousOn (logKernel p) (Set.Icc k⁻¹ (1/4)) := by
    intro r hr
    have hp := lt_of_lt_of_le (inv_pos.mpr hk) hr.1
    exact (continuousAt_const.div continuousAt_id hp.ne').continuousWithinAt
  exact h.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- The first radial integral evaluates to the logarithm of the
resolution divided by the fixed outer cutoff. -/
theorem logKernel_integral (p : ℕ) (hk : 4 ≤ k) :
    (∫ r in Set.Ioc k⁻¹ (1/4), logKernel p r) =
      radialFactor^p * Real.log (k / 4) := by
  have hp : 0 < k := by linarith
  simp only [logKernel,div_eq_mul_inv (radialFactor ^ p)]
  rw [integral_const_mul,← intervalIntegral.integral_of_le (inverse_le_quarter hk),
    integral_inv_of_pos (inv_pos.mpr hp) (by norm_num)]
  congr 2
  field_simp

/-- The squared radial reciprocal has finite mass on each truncated interval. -/
theorem inv_square_integrable (hk : 0 < k) :
    IntegrableOn (fun r : ℝ => (r^2)⁻¹) (Set.Ioc k⁻¹ (1/4)) := by
  have h : ContinuousOn (fun r : ℝ => (r^2)⁻¹) (Set.Icc k⁻¹ (1/4)) := by
    intro r hr
    have hp := lt_of_lt_of_le (inv_pos.mpr hk) hr.1
    exact ((continuousAt_id.pow 2).inv₀ (by exact pow_ne_zero _ hp.ne')).continuousWithinAt
  exact h.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- The integral of r⁻² on the annulus is exactly k − 4. -/
theorem inv_square_integral (hk : 4 ≤ k) :
    (∫ r in Set.Ioc k⁻¹ (1/4), (r^2)⁻¹) = k - 4 := by
  have hp : 0 < k := by linarith
  have hl := inverse_le_quarter hk
  have hz : (0:ℝ) ∉ Set.uIcc k⁻¹ (1/4) := by
    rw [Set.uIcc_of_le hl]
    exact fun h => (not_le_of_gt (inv_pos.mpr hp)) h.1
  rw [← intervalIntegral.integral_of_le hl,
    show (fun r : ℝ => (r^2)⁻¹) = (fun r : ℝ => r ^ (-2:ℤ)) by
      funext r;rw [zpow_neg];norm_num,
    integral_zpow (Or.inr ⟨by decide,hz⟩)]
  norm_num
  ring

/-- Integrability of the complete remainder. -/
theorem remainder_integrable (d p : ℕ) (hk : 0 < k) :
    IntegrableOn (radialRemainder d p k) (Set.Ioc k⁻¹ (1/4)) :=
  (integrableOn_const (C := (p:ℝ)*π^2) (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)).add ((inv_square_integrable hk).const_mul _)

/-- Absolute radial errors have an integral bounded independently of k. -/
theorem remainder_integral (d p : ℕ) (hk : 4 ≤ k) :
    (∫ r in Set.Ioc k⁻¹ (1/4), radialRemainder d p k r) ≤ p*π^2 + 4*p*d := by
  have hp : 0 < k := by linarith
  have hn := (inv_square_integrable hp).const_mul (4 * (p:ℝ) * d / k)
  have hc : IntegrableOn (fun _ : ℝ => (p:ℝ)*π^2) (Set.Ioc k⁻¹ (1/4)) :=
    integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  unfold radialRemainder
  rw [integral_add hc hn,integral_const_mul (4 * (p:ℝ) * d / k),inv_square_integral hk,
    setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,
    max_eq_left (sub_nonneg.mpr (inverse_le_quarter hk))]
  refine add_le_add (mul_le_of_le_one_left (by positivity) (by linarith [inv_pos.mpr hp])) ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith [show 0 ≤ (p:ℝ)*d by positivity]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
