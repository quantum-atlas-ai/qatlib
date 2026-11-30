/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Transport of Gibbs expectations and relative entropy

[GibbsExpect26], Section 6 and Lemma 13, use an invertible change of coordinates
to transport a Gibbs expectation and the KL convergence bound for its sampler.
For a differentiable bijection with positive Jacobian determinant, the
log-Jacobian correction preserves the partition function and the expectation
of a transported observable. Relative entropy is invariant under the induced
transport of measures. The construction of the particular radial bijection
and the sampler's convergence analysis are separate.

See [arXiv:2604.00656v1](https://arxiv.org/abs/2604.00656v1).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory InformationTheory

namespace Qatlib.Papers.GibbsExpect26.TailTransform

/-- Relative entropy is invariant under applying the inverse of a measurable
change of coordinates to both measures, including when the divergence is infinite. -/
theorem klDiv_map_symm_eq {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (h : E ≃ᵐ F) (ν μ : Measure F) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv (ν.map h.symm) (μ.map h.symm) = klDiv ν μ := by
  apply le_antisymm (klDiv_map_le ν μ h.symm.measurable)
  simpa only [MeasurableEquiv.map_map_symm] using
    (klDiv_map_le (ν.map h.symm) (μ.map h.symm) h.measurable)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A differentiable bijection with positive Jacobian determinant preserves the
Gibbs partition function and the normalized integral of any transported real
observable under the correction `f ∘ h - log det Dh`. The ratios represent
normalized expectations when the partition function is positive and the
observable is integrable under the Gibbs law. -/
theorem gibbs_expectation_change_variables (μ : Measure E) [μ.IsAddHaarMeasure]
    (h : E ≃ E) (Dh : E → E →L[ℝ] E)
    (hd : ∀ x, HasFDerivAt h (Dh x) x) (hdet : ∀ x, 0 < (Dh x).det)
    (f φ : E → ℝ) :
    let fh := fun x => f (h x) - Real.log (Dh x).det
    (∫ x, Real.exp (-fh x) ∂μ) = (∫ x, Real.exp (-f x) ∂μ) ∧
    (∫ x, Real.exp (-fh x) * φ (h x) ∂μ) / (∫ x, Real.exp (-fh x) ∂μ) =
      (∫ x, Real.exp (-f x) * φ x ∂μ) / (∫ x, Real.exp (-f x) ∂μ) := by
  dsimp only
  have hchange (g : E → ℝ) :
      (∫ x, g x ∂μ) = ∫ x, (Dh x).det * g (h x) ∂μ := by
    simpa only [Set.image_univ, Equiv.range_eq_univ, Measure.restrict_univ,
      abs_of_pos (hdet _), smul_eq_mul] using
      (integral_image_eq_integral_abs_det_fderiv_smul μ
        (s := Set.univ) MeasurableSet.univ (fun x _ => (hd x).hasFDerivWithinAt)
        h.injective.injOn g)
  have hw (x : E) :
      Real.exp (-(f (h x) - Real.log (Dh x).det)) =
        (Dh x).det * Real.exp (-f (h x)) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (hdet x)]
  have hZ : (∫ x, Real.exp (-(f (h x) - Real.log (Dh x).det)) ∂μ) =
      ∫ x, Real.exp (-f x) ∂μ := by
    simp_rw [hw]
    exact (hchange (fun x => Real.exp (-f x))).symm
  refine ⟨hZ, ?_⟩
  rw [hZ]
  congr 1
  simpa only [hw, mul_assoc] using (hchange (fun x => Real.exp (-f x) * φ x)).symm

end Qatlib.Papers.GibbsExpect26.TailTransform
