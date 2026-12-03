module

public import Qatlib.Concepts.FiniteProb.GaussianBounds.ConditionalDensityBias

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict consumer for the conditional off-diagonal density bias
-/

public section

namespace QatlibTests.ConditionalDensityBiasRegression

open Qatlib.Concepts.FiniteProb.GaussianBounds

/-- For centered planar residuals with the supplied pointwise product bound,
the weighted off-diagonal bias is at most three times the weighted residual
energy divided by the reference energy. -/
theorem centered_physical_offdiag_bias
    {ι : Type*} [Fintype ι] (a b : ℝ) (w u v : ι → ℝ)
    (hn : 0 < a ^ 2 + b ^ 2) (hnew : ∀ i, (a + u i) ^ 2 + (b + v i) ^ 2 ≠ 0)
    (hw : ∀ i, 0 ≤ w i) (hu : ∑ i, w i * u i = 0) (hv : ∑ i, w i * v i = 0)
    (hprod : ∀ i,
      |(2 * (a * u i + b * v i) + u i ^ 2 + v i ^ 2) *
        ((a + u i) * (b + v i) / ((a + u i) ^ 2 + (b + v i) ^ 2) -
          a * b / (a ^ 2 + b ^ 2))| ≤ 2 * (u i ^ 2 + v i ^ 2)) :
    |∑ i, w i * ((a + u i) * (b + v i) / ((a + u i) ^ 2 + (b + v i) ^ 2) -
      a * b / (a ^ 2 + b ^ 2))| ≤
      (3 / (a ^ 2 + b ^ 2)) * ∑ i, w i * (u i ^ 2 + v i ^ 2) := by
  let n := a ^ 2 + b ^ 2
  let p := a * b / n
  let E := fun i : ι => u i ^ 2 + v i ^ 2
  let k := fun i : ι => a * u i + b * v i
  let f := fun i : ι => (a + u i) * (b + v i) / ((a + u i) ^ 2 + (b + v i) ^ 2) - p
  let linear := fun i : ι => (a * v i + u i * b - 2 * k i * p) / n
  let rem := fun i : ι => (u i * v i - E i * p - (2 * k i + E i) * f i) / n
  have hBase : |p| ≤ 1 / 2 := by
    dsimp [p]
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, abs_mul]
    change |a| * |b| ≤ 1 / 2 * (a ^ 2 + b ^ 2)
    rw [← sq_abs a, ← sq_abs b]
    nlinarith only [sq_nonneg (|a| - |b|)]
  have hCenter : ∑ i, w i * linear i = 0 := by
    calc
      _ = ∑ i, ((b - 2 * a * p) / n * (w i * u i) +
          (a - 2 * b * p) / n * (w i * v i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [linear, k]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu, hv,
          mul_zero, mul_zero, add_zero]
  have hSplit (i : ι) : f i = linear i + rem i := by
    have hden : n + 2 * k i + E i = (a + u i) ^ 2 + (b + v i) ^ 2 := by
      dsimp only [n, k, E]
      ring
    have hden0 : n + 2 * k i + E i ≠ 0 := by
      rw [hden]
      exact hnew i
    have h := normalized_product_remainder a b (u i) (v i) n (k i) (E i) hn.ne' hden0
    rw [hden] at h
    change f i - linear i = rem i at h
    linarith only [h]
  have hBound (i : ι) : |rem i| ≤ (3 / n) * E i := by
    have hE : 0 ≤ E i := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hUV : |u i * v i| ≤ E i / 2 := by
      rw [abs_mul]
      dsimp only [E]
      rw [← sq_abs (u i), ← sq_abs (v i)]
      nlinarith only [sq_nonneg (|u i| - |v i|)]
    have hEP : |E i * p| ≤ E i / 2 := by
      rw [abs_mul, abs_of_nonneg hE]
      calc
        _ ≤ E i * (1 / 2) := mul_le_mul_of_nonneg_left hBase hE
        _ = _ := by ring
    have hProd : |(2 * k i + E i) * f i| ≤ 2 * E i := by
      simpa only [n, k, E, f, p, add_assoc] using hprod i
    have hSum : |u i * v i - E i * p - (2 * k i + E i) * f i| ≤ 3 * E i := by
      calc
        _ ≤ |u i * v i - E i * p| + |(2 * k i + E i) * f i| := abs_sub _ _
        _ ≤ (|u i * v i| + |E i * p|) + |(2 * k i + E i) * f i| :=
          add_le_add (abs_sub _ _) le_rfl
        _ ≤ (E i / 2 + E i / 2) + 2 * E i := add_le_add (add_le_add hUV hEP) hProd
        _ = _ := by ring
    dsimp only [rem]
    rw [abs_div, abs_of_pos hn]
    exact (div_le_div_of_nonneg_right hSum hn.le).trans_eq (by ring)
  exact abs_weighted_centered_remainder w f linear rem E (3 / n) hw hSplit hCenter hBound

end QatlibTests.ConditionalDensityBiasRegression
