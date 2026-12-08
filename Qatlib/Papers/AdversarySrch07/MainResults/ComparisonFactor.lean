/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.TraceNorm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-!
# The comparison-matrix congruence for ordered search

[ChildsLee2008], Lemma 6 ([arXiv:0708.3396v1](https://arxiv.org/abs/0708.3396v1)),
uses an invertible congruence to diagonalize the matrix in Eq. (5).
The lower-triangular factor below expresses its entries by telescoping the differences
of the ratios `v i / w i`. The adjacent-ratio hypothesis gives one positive diagonal
entry and strictly negative remaining entries.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace Qatlib.Papers.AdversarySrch07.MainResults

open Qatlib.Papers.AdversarySrch07.MainResults.TraceNorm (lemmaSixMatrix)

/-- The lower-triangular factor has the row weight `w i` on and below the diagonal. -/
def comparisonLowerFactor {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then w i else 0

/-- The diagonal coefficients are the initial ratio and its successive differences. -/
def comparisonDifference {m : ℕ} (t : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases (t 0) (fun i => t i.succ - t i.castSucc)

/-- Summing the successive differences through index `i` gives the ratio at `i`. -/
private theorem sum_comparison_difference {m : ℕ} (t : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (∑ k ∈ Finset.Iic i, comparisonDifference t k) = t i := by
  induction i using Fin.induction with
  | zero =>
      have hz : Finset.Iic (0 : Fin (m + 1)) = {0} := by
        ext k
        simp
      simp [hz, comparisonDifference]
  | succ i ih =>
      have hstep : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
        ext k
        simp only [Finset.mem_Iic, Finset.mem_insert, ← Fin.val_inj, Fin.le_iff_val_le_val,
          Fin.val_castSucc, Fin.val_succ]
        omega
      have hnew : i.succ ∉ Finset.Iic i.castSucc := by
        simp [Fin.le_iff_val_le_val]
      rw [hstep, Finset.sum_insert hnew, ih]
      simp only [comparisonDifference, Fin.cases_succ]
      ring

/-- The exact factorization of the comparison matrix in Eq. (5), using the ratios of
its two defining vectors. -/
theorem lemma_six_factorization (m : ℕ) (v w : Fin (m + 1) → ℝ)
    (hw : ∀ i, w i ≠ 0) :
    lemmaSixMatrix v w =
      comparisonLowerFactor w *
        Matrix.diagonal (comparisonDifference (fun i => v i / w i)) *
        (comparisonLowerFactor w).transpose := by
  let L := comparisonLowerFactor w
  let t (i : Fin (m + 1)) := v i / w i
  let d := comparisonDifference t
  change lemmaSixMatrix v w = L * Matrix.diagonal d * L.transpose
  ext i j
  symm
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hentry (k : Fin (m + 1)) :
      L i k * d k * L j k = if k ≤ min i j then (w i * w j) * d k else 0 := by
    by_cases hi : k ≤ i <;> by_cases hj : k ≤ j <;>
      simp [L, comparisonLowerFactor, *]
    ring
  simp_rw [hentry]
  have hfilter :
      (Finset.univ.filter fun k : Fin (m + 1) => k ≤ min i j) = Finset.Iic (min i j) := by
    ext k
    simp
  rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
  change (w i * w j) * (∑ k ∈ Finset.Iic (min i j), comparisonDifference t k) =
    lemmaSixMatrix v w i j
  rw [sum_comparison_difference]
  by_cases hij : i ≤ j
  · rw [min_eq_left hij]
    simp only [t, lemmaSixMatrix, ite_eq_left hij]
    calc
      _ = (v i / w i * w i) * w j := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (hw i)]
  · rw [min_eq_right (le_of_not_ge hij)]
    simp only [t, lemmaSixMatrix, ite_eq_right hij]
    calc
      _ = (v j / w j * w j) * w i := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (hw j)]

/-- Under the hypotheses of Lemma 6, an invertible congruence expresses the source
comparison matrix by a diagonal with one positive and all other entries negative. -/
theorem lemma_six_congruence (m : ℕ) (v w : Fin (m + 1) → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hratio : ∀ i : Fin m, w i.castSucc / w i.succ < v i.castSucc / v i.succ) :
    ∃ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (d : Fin (m + 1) → ℝ),
      lemmaSixMatrix v w = L * Matrix.diagonal d * L.transpose ∧
        IsUnit L.det ∧ 0 < d 0 ∧ ∀ i : Fin m, d i.succ < 0 := by
  let L := comparisonLowerFactor w
  let t (i : Fin (m + 1)) := v i / w i
  let d := comparisonDifference t
  refine ⟨L, d, lemma_six_factorization m v w (fun i => (hw i).ne'), ?_, ?_, ?_⟩
  · apply isUnit_iff_ne_zero.mpr
    have htri : L.IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      simp [L, comparisonLowerFactor, not_le_of_gt hij]
    rw [Matrix.det_of_isLowerTriangular L htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by simpa [L, comparisonLowerFactor] using
      (hw i).ne')
  · exact div_pos (hv 0) (hw 0)
  · intro i
    have hcross := (div_lt_div_iff₀ (hw i.succ) (hv i.succ)).mp (hratio i)
    have hlt : t i.succ < t i.castSucc := by
      apply (div_lt_div_iff₀ (hw i.succ) (hw i.castSucc)).mpr
      simpa only [mul_comm (v i.succ) (w i.castSucc)] using hcross
    simpa only [d, comparisonDifference, Fin.cases_succ] using sub_neg.mpr hlt

end Qatlib.Papers.AdversarySrch07.MainResults
