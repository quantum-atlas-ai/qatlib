/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Born
public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Equation33

@[expose] public section

/-!
# Theorem 1 for arbitrary centered unit-variance couplings

Compare the two actual limits at fixed depth and angles. Independence
is supplied by the product probability law, with one variable per
unordered pair. Symmetry of the single-site law, Gaussian tails and
an interchange of maximization with either limit are unnecessary.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message MeasureTheory Filter Topology

variable {p : ℕ} (β γ : Fin p → ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Eqs. (6.2)–(6.3), computed directly from the finite Born law. -/
theorem ensemble_limit (h₀ : ∫ y, y ∂μ = 0) (h₁ : ∫ y, y^2 ∂μ = 1) :
    Tendsto (fun n => (average β γ μ n:ℂ)) atTop (𝓝 (nuPInf β γ)) := by
  refine (integral_limit β γ h₀ h₁).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact (mean_formula β γ h₁ hn).symm

/-- The common limit is real since the energies before taking the limit are real. -/
theorem real_limit (h₀ : ∫ y, y ∂μ = 0) (h₁ : ∫ y, y^2 ∂μ = 1) :
    Tendsto (average β γ μ) atTop (𝓝 (nuPInf β γ).re) ∧ (nuPInf β γ).im = 0 := by
  have h := ensemble_limit β γ h₀ h₁
  refine ⟨Complex.continuous_re.continuousAt.tendsto.comp h,?_⟩
  have he := (Complex.continuous_im.tendsto _).comp h
  simp only [Function.comp_def,Complex.ofReal_im] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

/-- For any fixed angles the SK ensemble mean, the large-degree
MaxCut readout and Eq. (33) of reference [13] give one common value. -/
theorem theorem_one (h₀ : ∫ y, y ∂μ = 0) (h₁ : ∫ y, y^2 ∂μ = 1) :
    Tendsto (fun n => (average β γ μ n:ℂ)) atTop (𝓝 (nuPInf β γ)) ∧
    Tendsto (nuPF β γ) atTop (𝓝 (nuPInf β γ)) ∧
    SK.equation33 γ (SK.W β γ) = nuPInf β γ :=
  ⟨ensemble_limit β γ h₀ h₁,degree_limit β γ,SK.equation33_value γ _ (SK.W_solves β γ)⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
