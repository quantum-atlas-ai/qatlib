/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Spectrum.SpectralForms.HilbertBounds.Bilinear
public import Qatlib.Papers.SortDistinct01.MainResults.OrderedSearch
public import Qatlib.Papers.SortDistinct01.MainResults.Sorting
public import Qatlib.Papers.SortDistinct01.MainResults.ElementDistinctness

@[expose] public section

/-!
# One-query potential bounds from regrouped sums

The norm estimate for the finite Hilbert form discharges the analytic hypothesis in the
reductions for [HoyerNeerbekShi2001], Lemmas 7, 8 and 10. Each result assumes the
regrouped upper bound by the full finite Hilbert form and the indicated squared-norm budgets.
The source uses an anti-diagonal cutoff in its matrix.
-/

open Qatlib.Foundations.SpectralForms.HilbertBounds
open scoped BigOperators ComplexInnerProductSpace

namespace Qatlib.Papers.SortDistinct01.MainResults.Hilbert

open Qatlib.Papers.SortDistinct01.MainResults.OrderedSearch in
/-- Ordered-search potential changes by at most πN given the regrouped sum and its squared-norm budget. -/
theorem ordered_step_bound_of_regrouping {Z N T : ℕ} (hN : 2 ≤ N)
    (ψ : {x : Fin N → Bool // x ≠ fun _ => false} → ℕ → QState Z N)
    (U : QState Z N ≃ₗᵢ[ℂ] QState Z N)
    (_hunit : ∀ x j, ‖ψ x j‖ = 1)
    (_hstep : ∀ x j, ψ x (j + 1) = U (phaseOracle (signOf x.1) (ψ x j)))
    {j : ℕ} (_hj : j < T)
    (γ δ : Fin (N - 1) → ℝ)
    (hregroup : |orderedPotential ψ j - orderedPotential ψ (j + 1)|
      ≤ 2 * ∑ i : Fin (N - 1), ∑ k : Fin (N - 1), γ i * (1 / ((i : ℝ) + (k : ℝ) + 1)) * δ k)
    (hnorm : (∑ i : Fin (N - 1), (γ i) ^ 2) + (∑ k : Fin (N - 1), (δ k) ^ 2) ≤ (N : ℝ)) :
    |orderedPotential ψ j - orderedPotential ψ (j + 1)| ≤ Real.pi * (N : ℝ) := by
  apply lemma7_ordered_step_bound hN ψ U _hunit _hstep _hj γ δ hregroup _ hnorm
  simpa only [hilbEntry] using hilbert_bilinear_norm (N - 1) γ δ

open Qatlib.Papers.SortDistinct01.MainResults.Sorting in
/-- Sorting potential changes by at most 2πN! given the regrouped sum and its squared-norm budget. -/
theorem sorting_step_bound_of_regrouping {Z N T : ℕ} (hN : 2 ≤ N)
    (χ : Equiv.Perm (Fin N) → Fin N → ℂ)
    (ψ : Equiv.Perm (Fin N) → ℕ → QState Z N)
    (U : QState Z N ≃ₗᵢ[ℂ] QState Z N)
    (_hunit : ∀ x j, ‖ψ x j‖ = 1)
    (_hstep : ∀ x j, ψ x (j + 1) = U (phaseOracle (χ x) (ψ x j)))
    {j : ℕ} (_hj : j < T)
    (γ : Fin (N - 1) → ℝ)
    (hregroup : |sortingPotential (by omega : 0 < N) ψ j
        - sortingPotential (by omega : 0 < N) ψ (j + 1)|
      ≤ 2 * ∑ i : Fin (N - 1), ∑ k : Fin (N - 1),
          γ i * (1 / ((i : ℝ) + (k : ℝ) + 1)) * γ k)
    (hnorm : (∑ i : Fin (N - 1), (γ i) ^ 2) ≤ (Nat.factorial N : ℝ)) :
    |sortingPotential (by omega : 0 < N) ψ j
        - sortingPotential (by omega : 0 < N) ψ (j + 1)|
      ≤ 2 * Real.pi * (Nat.factorial N : ℝ) := by
  apply lemma8_sorting_step_bound hN χ ψ U _hunit _hstep _hj γ hregroup _ hnorm
  simpa only [hilbEntry] using hilbert_bilinear_norm (N - 1) γ γ

open Qatlib.Papers.SortDistinct01.MainResults.ElementDistinctness in
/-- For annotated permutations, the regrouped sum and the two norm budgets give a 2πN!√N bound. -/
theorem distinctness_step_bound_of_regrouping {Z N T : ℕ} (hN : 2 ≤ N)
    (χ : AnnotPerm N → Fin N → ℂ)
    (ψ : AnnotPerm N → ℕ → QState Z N)
    (U : QState Z N ≃ₗᵢ[ℂ] QState Z N)
    (_hunit : ∀ x j, ‖ψ x j‖ = 1)
    (_hstep : ∀ x j, ψ x (j + 1) = U (phaseOracle (χ x) (ψ x j)))
    {j : ℕ} (_hj : j < T)
    (γ δ : Fin (N - 1) → ℝ)
    (hregroup : |annotPotential (by omega : 0 < N) ψ j
        - annotPotential (by omega : 0 < N) ψ (j + 1)|
      ≤ 2 * ∑ i : Fin (N - 1), ∑ k : Fin (N - 1),
          γ i * (1 / ((i : ℝ) + (k : ℝ) + 1)) * δ k)
    (hγnorm : (∑ i : Fin (N - 1), (γ i) ^ 2) ≤ (Nat.factorial N : ℝ))
    (hδnorm : (∑ k : Fin (N - 1), (δ k) ^ 2)
      ≤ (Nat.factorial N : ℝ) * ((N : ℝ) - 1)) :
    |annotPotential (by omega : 0 < N) ψ j
        - annotPotential (by omega : 0 < N) ψ (j + 1)|
      ≤ 2 * Real.pi * (Nat.factorial N : ℝ) * Real.sqrt (N : ℝ) := by
  apply lemma10_element_distinctness_step_bound hN χ ψ U _hunit _hstep _hj γ δ hregroup _ hγnorm hδnorm
  simpa only [hilbEntry] using hilbert_bilinear_norm (N - 1) γ δ

end Qatlib.Papers.SortDistinct01.MainResults.Hilbert
