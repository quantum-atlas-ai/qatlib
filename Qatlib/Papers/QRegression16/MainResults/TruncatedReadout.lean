/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QRegression16.MainResults.Readout.SourceReadout
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Singular-mode truncation and signed ancilla readout

[Schuld, Sinayskiy and Petruccione, Sections II–IV](https://arxiv.org/abs/1601.07823v2)
use a low-rank approximation to the density matrix associated with the
training data. For a supplied singular decomposition, the prediction error
from discarding modes is controlled by the joint alignment of the input
and labels with those modes. The bound retains the inverse singular values.

Measuring the ancilla in the plus/minus basis recovers the signed retained
prediction. The final estimate separates the statistical error in the plus
probability from the truncation error. State preparation and spectral
resolution are inputs to this calculation.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators Matrix Classical
open Qatlib.Papers.QRegression16.MainResults.SourceModel
open Qatlib.Papers.QRegression16.MainResults.Readout

namespace Qatlib.Papers.QRegression16.MainResults.TruncatedReadout

/-- Remove a specified set of singular modes by assigning them zero inverse
weight in the source prediction formula. -/
def retainedSpectrum {R : ℕ} (discarded : Finset (Fin R)) (σ : Fin R → ℝ) (j : Fin R) : ℝ :=
  if j ∈ discarded then 0 else σ j

/-- The difference between the full and retained predictions is precisely the
sum of discarded terms in Eq. (3). -/
theorem prediction_difference {N M R : ℕ} (discarded : Finset (Fin R)) (σ : Fin R → ℝ)
    (U : Matrix (Fin M) (Fin R) ℝ) (V : Matrix (Fin N) (Fin R) ℝ)
    (x : Fin N → ℝ) (y : Fin M → ℝ) :
    predictionFromSVD σ U V x y - predictionFromSVD (retainedSpectrum discarded σ) U V x y =
      ∑ j ∈ discarded, ((Vᵀ *ᵥ x) j) * (((Uᵀ *ᵥ y) j) / σ j) := by
  let f (j : Fin R) := ((Vᵀ *ᵥ x) j) * (((Uᵀ *ᵥ y) j) / σ j)
  calc
    _ = ∑ j : Fin R, if j ∈ discarded then f j else 0 := by
      unfold predictionFromSVD
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ discarded
      · simp [retainedSpectrum, f, hj, div_eq_mul_inv]
        ring
      · simp [retainedSpectrum, hj]
    _ = _ := by
      rw [← Finset.sum_filter]
      rw [show Finset.univ.filter (fun j : Fin R => j ∈ discarded) = discarded by ext j; simp]

/-- Truncation is bounded by the product of the query tail norm and the
singular-value-weighted label tail norm. -/
theorem abs_prediction_difference_le {N M R : ℕ} (discarded : Finset (Fin R)) (σ : Fin R → ℝ)
    (U : Matrix (Fin M) (Fin R) ℝ) (V : Matrix (Fin N) (Fin R) ℝ)
    (x : Fin N → ℝ) (y : Fin M → ℝ) :
    |predictionFromSVD σ U V x y - predictionFromSVD (retainedSpectrum discarded σ) U V x y| ≤
      Real.sqrt ((∑ j ∈ discarded, ((Vᵀ *ᵥ x) j) ^ 2) *
        ∑ j ∈ discarded, (((Uᵀ *ᵥ y) j) / σ j) ^ 2) := by
  rw [prediction_difference]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq discarded (fun j => (Vᵀ *ᵥ x) j)
    (fun j => ((Uᵀ *ᵥ y) j) / σ j)

/-- The plus-outcome Born weight after Hadamard readout of the ancilla
superposition with register branches `u` and `v`. -/
def plusWeight {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ j, ((u j + v j) / 2) ^ 2

/-- The plus-outcome weight for unit branches is one half plus one half
of their signed real overlap. -/
theorem plus_weight_eq {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (hu : sourceInner u u = 1) (hv : sourceInner v v = 1) :
    plusWeight u v = 1 / 2 + (1 / 2) * sourceInner u v := by
  calc
    _ = ∑ j, (u j * u j + v j * v j + 2 * (u j * v j)) / 4 := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (sourceInner u u + sourceInner v v + 2 * sourceInner u v) / 4 := by
      unfold sourceInner
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [hu, hv]; ring

/-- The normalized source branches encode the prediction in the plus
probability of the actual ancilla readout. -/
theorem plus_weight_prediction {N M R : ℕ} (σ : Fin R → ℝ)
    (U : Matrix (Fin M) (Fin R) ℝ) (V : Matrix (Fin N) (Fin R) ℝ)
    (c p : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hp : p = ∑ j, (c / σ j) ^ 2) (hp0 : 0 < p)
    (hx : sourceInner x x = 1) (hy : sourceInner y y = 1) :
    plusWeight (psiOne σ U V c p) (psiTwo x y) =
      1 / 2 + c / (2 * Real.sqrt p) * predictionFromSVD σ U V x y := by
  obtain ⟨h1, _, _, hoff⟩ := source_readout_from_offdiagonal σ U V c p x y hU hV hp hp0 hx hy
  rw [ancillaDensity_01] at hoff
  rw [plus_weight_eq _ _ h1 (inner_psiTwo_normalized x y hx hy), hoff]

/-- An estimate of the retained circuit's plus probability yields a
signed prediction for the full data with separate measurement and
discarded-mode error terms. -/
theorem measured_truncated_prediction_error {N M R : ℕ} (discarded : Finset (Fin R))
    (σ : Fin R → ℝ) (U : Matrix (Fin M) (Fin R) ℝ) (V : Matrix (Fin N) (Fin R) ℝ)
    (x : Fin N → ℝ) (y : Fin M → ℝ) (c p q ε : ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hc : 0 < c) (hp : 0 < p)
    (hpnorm : p = ∑ j, (c / retainedSpectrum discarded σ j) ^ 2)
    (hx : sourceInner x x = 1) (hy : sourceInner y y = 1)
    (hq : |q - plusWeight (psiOne (retainedSpectrum discarded σ) U V c p) (psiTwo x y)| ≤ ε) :
    |(2 * Real.sqrt p / c) * (q - 1 / 2) - predictionFromSVD σ U V x y| ≤
      (2 * Real.sqrt p / c) * ε +
        Real.sqrt ((∑ j ∈ discarded, ((Vᵀ *ᵥ x) j) ^ 2) *
          ∑ j ∈ discarded, (((Uᵀ *ᵥ y) j) / σ j) ^ 2) := by
  let scale := 2 * Real.sqrt p / c
  let q₀ := plusWeight (psiOne (retainedSpectrum discarded σ) U V c p) (psiTwo x y)
  let p₀ := predictionFromSVD (retainedSpectrum discarded σ) U V x y
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hcal : scale * (q₀ - 1 / 2) = p₀ := by
    dsimp only [scale, q₀, p₀]
    rw [plus_weight_prediction _ U V c p x y hU hV hpnorm hp hx hy]
    field_simp [hc.ne', (Real.sqrt_pos.2 hp).ne']
    ring
  have hmeasurement : |scale * (q - 1 / 2) - p₀| ≤ scale * ε := by
    rw [← hcal, ← mul_sub, show q - 1 / 2 - (q₀ - 1 / 2) = q - q₀ by ring,
      abs_mul, abs_of_nonneg hscale]
    exact mul_le_mul_of_nonneg_left hq hscale
  calc
    _ ≤ |scale * (q - 1 / 2) - p₀| + |p₀ - predictionFromSVD σ U V x y| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add hmeasurement (by
      rw [abs_sub_comm]
      exact abs_prediction_difference_le discarded σ U V x y)

end Qatlib.Papers.QRegression16.MainResults.TruncatedReadout
