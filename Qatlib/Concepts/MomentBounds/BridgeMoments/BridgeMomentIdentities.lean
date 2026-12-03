/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic.Ring

/-!
# Second moments of probability observables

A scaled variance equals the integral of a centered square. For a pair of integrable squared
observables, a mixed-moment identity converts the squared difference to a second-moment gap.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace Qatlib.Concepts.MomentBounds.BridgeMoments

open MeasureTheory

/-- The density-scaled second-moment gap under a probability law is the
integral of the centred square. For a bridge, the measure is the free
midpoint law and the observable is the product of two survival weights. -/
theorem midpoint_defect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (w : Ω → ℝ) (hw : Integrable w μ)
    (hw2 : Integrable (fun z => w z ^ 2) μ) (p : ℝ) (hp : 0 ≤ p) :
    p * (∫ z, w z ^ 2 ∂μ) - p * (∫ z, w z ∂μ) ^ 2 =
      p * (∫ z, (w z - ∫ t, w t ∂μ) ^ 2 ∂μ) ∧
    0 ≤ p * (∫ z, (w z - ∫ t, w t ∂μ) ^ 2 ∂μ) := by
  let m := ∫ z, w z ∂μ
  have expand (z : Ω) : (w z - m) ^ 2 = (w z ^ 2 - (2 * m) * w z) + m ^ 2 := by
    ring
  have hscaled : Integrable (fun z => (2 * m) * w z) μ := hw.const_mul (2 * m)
  have hdiff : Integrable (fun z => w z ^ 2 - (2 * m) * w z) μ := hw2.sub hscaled
  have hcenter :
      (∫ z, (w z - m) ^ 2 ∂μ) = (∫ z, w z ^ 2 ∂μ) - m ^ 2 := by
    rw [show (fun z => (w z - m) ^ 2) =
        (fun z => (w z ^ 2 - (2 * m) * w z) + m ^ 2) from funext expand,
      integral_add hdiff (integrable_const (m ^ 2)),
      integral_sub hw2 hscaled, integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change (∫ z, w z ^ 2 ∂μ) - (2 * m) * m + m ^ 2 = (∫ z, w z ^ 2 ∂μ) - m ^ 2
    ring
  change p * (∫ z, w z ^ 2 ∂μ) - p * m ^ 2 =
    p * (∫ z, (w z - m) ^ 2 ∂μ) ∧ 0 ≤ p * (∫ z, (w z - m) ^ 2 ∂μ)
  constructor
  · rw [hcenter]
    ring
  · exact mul_nonneg hp (integral_nonneg (fun z => sq_nonneg (w z - m)))

/-- Nested conditional expectations have a common mixed moment with the
coarse second moment. This identity turns that equality into the
second-moment gap of the two squared marginals. -/
theorem nested_moment_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fine coarse : Ω → ℝ)
    (hf : Integrable (fun z => fine z ^ 2) μ)
    (hc : Integrable (fun z => coarse z ^ 2) μ)
    (hfc : Integrable (fun z => fine z * coarse z) μ)
    (hmixed : (∫ z, fine z * coarse z ∂μ) = ∫ z, coarse z ^ 2 ∂μ) :
    (∫ z, (fine z - coarse z) ^ 2 ∂μ) =
      (∫ z, fine z ^ 2 ∂μ) - ∫ z, coarse z ^ 2 ∂μ := by
  have expand (z : Ω) :
      (fine z - coarse z) ^ 2 =
        (fine z ^ 2 - 2 * (fine z * coarse z)) + coarse z ^ 2 := by
    ring
  have hscaled : Integrable (fun z => 2 * (fine z * coarse z)) μ := hfc.const_mul 2
  have hdiff : Integrable (fun z => fine z ^ 2 - 2 * (fine z * coarse z)) μ :=
    hf.sub hscaled
  rw [show (fun z => (fine z - coarse z) ^ 2) =
      (fun z => (fine z ^ 2 - 2 * (fine z * coarse z)) + coarse z ^ 2) from funext expand,
    integral_add hdiff hc, integral_sub hf hscaled, integral_const_mul, hmixed]
  ring

end Qatlib.Concepts.MomentBounds.BridgeMoments
