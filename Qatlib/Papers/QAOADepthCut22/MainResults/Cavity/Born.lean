/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Finite-size formula for the mean SK energy per spin

Average the Born expectation of the actual alternating circuit.
Linearity of integration across the finite path and bond sums is
justified by absolute integrability of each contribution.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open MeasureTheory Definitions Message

variable {p n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (β γ : Fin p → ℝ)

/-- Average over the entire real coupling array at fixed angles. -/
def average (μ : Measure ℝ) (n : ℕ) :=
  ∫ J, instanceEnergy β γ J ∂couplings μ n

private theorem edge_integrable (h₁ : ∫ y, y^2 ∂μ = 1) (e : Bond n) :
    Integrable (fun J => ∑ z, contribution β γ z e J) (couplings μ n) :=
  integrable_finsetSum _ fun z _ => contribution_integrable γ z e β h₁

/-- A finite second moment suffices for the actual per-instance energy
to be integrable. The second moment is fixed to one in Eq. (6.1). -/
theorem instance_integrable (h₁ : ∫ y, y^2 ∂μ = 1) (hn : 0 < n) :
    Integrable (fun J => instanceEnergy β γ J) (couplings μ n) := by
  have he : Integrable (fun J => (instanceEnergy β γ J:ℂ)) (couplings μ n) := by
    simp only [energy_expansion β γ hn]
    exact (integrable_finsetSum _ (fun e _ => edge_integrable β γ h₁ e)).div_const _
  exact he.re

/-- The per-spin mean is the rescaled marked sum for every n ≥ 2. -/
theorem mean_formula (h₁ : ∫ y, y^2 ∂μ = 1) (hn : 2 ≤ n) :
    (average β γ μ n : ℂ) = energyDensity β γ n (ordinary μ n) (rescale μ n) := by
  unfold average
  rw [← integral_complex_ofReal]
  simp only [energy_expansion β γ (show 0 < n by omega)]
  rw [integral_div,integral_finsetSum _ (fun e _ => edge_integrable β γ h₁ e),
    ← total_reduction β γ (ordinary μ n) (rescale μ n) hn]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_finsetSum _ (fun z _ => contribution_integrable γ z e β h₁)]
  exact Finset.sum_congr rfl fun z _ => contribution_average γ z e β

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
