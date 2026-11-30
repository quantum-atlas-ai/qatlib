/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Qatlib.Papers.DerivPricing26.CIRPricing.AmplitudeFromPoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error of finite density loading

[HermanEtAl2026DerivPricing], Lemma 5.1 and Theorem 5.1 of the
[arXiv v1 preprint](https://arxiv.org/abs/2602.03725v1) compare the grid law with the
measurement law of an approximate square-root density. This module treats the finite
grid after sampling and undoing any common amplitude scale. It bounds the Euclidean
error of the raw amplitudes and the total variation error after normalization.
The quadrature error, polynomial construction, quantum circuit and gate costs require
separate arguments.
-/

public section

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.DerivPricing26.DensityLoading

/-- Squared coordinate bounds yield the dimension-dependent Euclidean error for
the sampled square roots, with one tolerance for all grid points. -/
theorem sampled_amplitude_error {ι : Type*} [Fintype ι] (p h : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hclose : ∀ i, |Real.sqrt (p i) - h i| ≤ δ) :
    ‖(WithLp.toLp 2 (fun i => Real.sqrt (p i)) : EuclideanSpace ℝ ι) -
      WithLp.toLp 2 h‖ ≤ Real.sqrt (Fintype.card ι) * δ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : ι, δ ^ 2 := Finset.sum_le_sum fun i _ => by
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hδ).2 (hclose i)
    _ = _ := by simp [nsmul_eq_mul]

/-- If the aggregate square-root approximation error budget is less than the
grid mass, the approximate measurement law exists and its total variation distance
from the target grid law is at most `3 card(ι) δ / ∑ i, p i`.
This is the normalization step of density loading, with the common quadrature
weight cancelled from both laws. -/
theorem normalized_density_tv_le {ι : Type*} [Fintype ι] (p h : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∀ i, p i ≤ 1) (hclose : ∀ i, |Real.sqrt (p i) - h i| ≤ δ)
    (hmass : 3 * (Fintype.card ι : ℝ) * δ < ∑ i, p i) :
    0 < (∑ i, h i ^ 2) ∧
      (1 / 2 : ℝ) * (∑ i, |p i / (∑ j, p j) - h i ^ 2 / (∑ j, h j ^ 2)|) ≤
        3 * (Fintype.card ι : ℝ) * δ / (∑ j, p j) := by
  let P := ∑ i, p i
  let H := ∑ i, h i ^ 2
  let E := ∑ i, |p i - h i ^ 2|
  have hE : E ≤ 3 * (Fintype.card ι : ℝ) * δ := by
    calc
      E ≤ ∑ _i : ι, 3 * δ := Finset.sum_le_sum fun i _ =>
        Qatlib.Papers.DerivPricing26.CIRPricing.AmplitudeFromPoly.lemmaF1_uniform
          p h hδ hδ₁ hp₀ hp₁ hclose i
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hPH : |P - H| ≤ E := by
    rw [show P - H = ∑ i, (p i - h i ^ 2) by simp [P, H, Finset.sum_sub_distrib]]
    exact Finset.abs_sum_le_sum_abs _ _
  have hP : 0 < P := lt_of_le_of_lt (by positivity) hmass
  have hH : 0 < H := by linarith [(abs_le.mp hPH).2]
  refine ⟨hH, ?_⟩
  change (1 / 2 : ℝ) * (∑ i, |p i / P - h i ^ 2 / H|) ≤ _ / P
  have hsum : (∑ i, |p i / P - h i ^ 2 / H|) ≤ E / P + |P - H| / P := by
    calc
      _ ≤ ∑ i, (|p i - h i ^ 2| / P + h i ^ 2 * |1 / P - 1 / H|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have heq : p i / P - h i ^ 2 / H =
            (p i - h i ^ 2) / P + h i ^ 2 * (1 / P - 1 / H) := by ring
        rw [heq]
        calc
          _ ≤ |(p i - h i ^ 2) / P| + |h i ^ 2 * (1 / P - 1 / H)| := abs_add_le _ _
          _ = _ := by rw [abs_div, abs_of_pos hP, abs_mul,
            abs_of_nonneg (sq_nonneg (h i))]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
        change E / P + H * |1 / P - 1 / H| = E / P + |P - H| / P
        rw [show 1 / P - 1 / H = (H - P) / (P * H) by field_simp, abs_div,
          abs_of_pos (mul_pos hP hH), abs_sub_comm H P]
        field_simp
  linarith [div_le_div_of_nonneg_right hPH hP.le, div_le_div_of_nonneg_right hE hP.le]

end Qatlib.Papers.DerivPricing26.DensityLoading
