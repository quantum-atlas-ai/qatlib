/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.MeanCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrability of the singular reciprocal and convergence of its means

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}
open scoped ENNReal

/-- The improper first moment is integrable in all dimensions d≥3. The proof
uses finite grid bounds uniform in the regularization parameter. -/
theorem band_integrable (hd : 3 ≤ d) : Integrable (fun z => (band z)⁻¹) (angular d) := by
  have : NeZero d := ⟨by omega⟩
  have hp := band_ae_pos d
  have hn : ∀ᵐ z ∂angular d, 0 ≤ (band z)⁻¹ :=
    hp.mono (fun _ h => (inv_pos.mpr h).le)
  refine ⟨(continuous_band d).measurable.inv.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  have ht : Tendsto
      (fun j => ∫⁻ z, ENNReal.ofReal (smooth j z) ∂angular d) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (band z)⁻¹ ∂angular d)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun j => (smooth_continuous d j).measurable.ennreal_ofReal.aemeasurable) ?_ ?_
    · exact hp.mono (fun z hz i j hij => ENNReal.ofReal_le_ofReal (smooth_mono hz hij))
    · exact hp.mono (fun z hz => ENNReal.tendsto_ofReal (smooth_limit hz))
  refine lt_of_le_of_lt (le_of_tendsto' ht ?_)
    (ENNReal.ofReal_lt_top (r := 1 + (3^(d+1)+1)/16))
  intro j
  rw [← ofReal_integral_eq_lintegral_ofReal (smooth_integrable d j)
    (Eventually.of_forall (smooth_nonneg j))]
  exact ENNReal.ofReal_le_ofReal (approxMean_bound hd j)

/-- Limit identification with normalized angular integration. -/
theorem mean_limit (hd : 3 ≤ d) : Tendsto (approxMean d) atTop (𝓝 (continuum d)) := by
  have : NeZero d := ⟨by omega⟩
  exact integral_tendsto_of_tendsto_of_monotone (smooth_integrable d) (band_integrable hd)
    ((band_ae_pos d).mono (fun _ hz => smooth_mono hz))
    ((band_ae_pos d).mono (fun _ hz => smooth_limit hz))

theorem mean_le (hd : 3 ≤ d) (j : ℕ) : approxMean d j ≤ continuum d := by
  have : NeZero d := ⟨by omega⟩
  exact ge_of_tendsto (mean_limit hd) ((eventually_ge_atTop j).mono
    (fun _ h => approxMean_monotone d h))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
