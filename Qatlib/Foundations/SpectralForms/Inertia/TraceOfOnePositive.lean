/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Trace formulas for real symmetric matrices

A real symmetric matrix with nonnegative trace and exactly one positive eigenvalue
has Euclidean operator norm equal to that eigenvalue. Splitting the spectrum at zero
also gives positive semidefinite witnesses whose trace sum is the sum of absolute
eigenvalues.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Foundations.SpectralForms.Inertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem sum_abs_add_sum {f : ι → ℝ} {k : ι}
    (hk : 0 ≤ f k) (hrest : ∀ i, i ≠ k → f i ≤ 0) :
    (∑ i, |f i|) + (∑ i, f i) = 2 * f k := by
  rw [← Finset.sum_add_distrib]
  calc
    ∑ i, (|f i| + f i) = |f k| + f k := by
      apply Finset.sum_eq_single k
      · intro i _ hi
        rw [abs_of_nonpos (hrest i hi), neg_add_cancel]
      · simp
    _ = _ := by rw [abs_of_nonneg hk]; ring

private theorem norm_eq_of_unique_positive {f : ι → ℝ} {k : ι}
    (hk : 0 ≤ f k) (hrest : ∀ i, i ≠ k → f i ≤ 0) (htrace : 0 ≤ ∑ i, f i) :
    ‖f‖ = f k := by
  classical
  have hnonneg (i : ι) (hi : i ∈ Finset.univ.erase k) : 0 ≤ -f i :=
    neg_nonneg.mpr (hrest i (Finset.ne_of_mem_erase hi))
  have hbudget : ∑ i ∈ Finset.univ.erase k, -f i ≤ f k := by
    rw [Finset.sum_neg_distrib]
    have total := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
    linarith
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg hk).2
    intro i
    rcases eq_or_ne i k with rfl | hi
    · simp [Real.norm_eq_abs, abs_of_nonneg hk]
    · rw [Real.norm_eq_abs, abs_of_nonpos (hrest i hi)]
      exact (Finset.single_le_sum hnonneg (by simp [hi] : i ∈ Finset.univ.erase k)).trans hbudget
  · simpa only [Real.norm_eq_abs, abs_of_nonneg hk] using norm_le_pi_norm f k

/-- If the trace is nonnegative and precisely one eigenvalue is positive, the sum of
absolute eigenvalues plus the trace is twice the Euclidean operator norm. -/
theorem sum_abs_eigenvalues_add_trace_of_one_positive {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (htrace : 0 ≤ A.trace)
    (hpos : {i | 0 < hA.eigenvalues i}.ncard = 1) :
    (∑ i, |hA.eigenvalues i|) + A.trace = 2 * ‖A‖ := by
  classical
  obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp hpos
  have hp : 0 < hA.eigenvalues k := by
    change k ∈ {i | 0 < hA.eigenvalues i}
    simp [hk]
  have hother (i : ι) (hi : i ≠ k) : hA.eigenvalues i ≤ 0 := by
    apply le_of_not_gt
    change i ∉ {j | 0 < hA.eigenvalues j}
    simp [hk, hi]
  have ht : A.trace = ∑ i, hA.eigenvalues i := hA.trace_eq_sum_eigenvalues
  have hop : ‖A‖ = ‖hA.eigenvalues‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  rw [ht, hop, norm_eq_of_unique_positive hp.le hother (ht ▸ htrace)]
  exact sum_abs_add_sum hp.le hother

/-- A real symmetric matrix splits as the difference of positive semidefinite matrices
with orthogonal ranges whose total trace is its sum of absolute eigenvalues. -/
theorem exists_psd_difference_trace {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ P Q : Matrix ι ι ℝ, P.PosSemidef ∧ Q.PosSemidef ∧ P - Q = A ∧
      (P + Q).trace = (∑ i, |hA.eigenvalues i|) ∧ P * Q = 0 := by
  classical
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let part (f : ι → ℝ) := U * diagonal f * Uᴴ
  have hu : Uᴴ * U = 1 := Matrix.UnitaryGroup.star_mul_self hA.eigenvectorUnitary
  have hpart (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) : (part f).PosSemidef :=
    (Matrix.PosSemidef.diagonal hf).mul_mul_conjTranspose_same U
  have htr (f : ι → ℝ) : (part f).trace = ∑ i, f i := by
    change (U * diagonal f * Uᴴ).trace = _
    rw [Matrix.trace_mul_cycle, hu, one_mul, Matrix.trace_diagonal]
  let p := fun i => max (hA.eigenvalues i) 0
  let q := fun i => max (-hA.eigenvalues i) 0
  refine ⟨part p, part q, hpart p (fun i => le_max_right _ _),
    hpart q (fun i => le_max_right _ _), ?_, ?_, ?_⟩
  · have pq : p - q = hA.eigenvalues := by
      funext i
      change max (hA.eigenvalues i) 0 - max (-hA.eigenvalues i) 0 = hA.eigenvalues i
      rcases le_total 0 (hA.eigenvalues i) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hspec : A = part hA.eigenvalues := hA.spectral_theorem
    calc
      part p - part q = part hA.eigenvalues := by
        change U * diagonal p * Uᴴ - U * diagonal q * Uᴴ = U * diagonal hA.eigenvalues * Uᴴ
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
        change U * diagonal (p - q) * Uᴴ = _
        rw [pq]
      _ = A := hspec.symm
  · rw [Matrix.trace_add, htr, htr, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change max (hA.eigenvalues i) 0 + max (-hA.eigenvalues i) 0 = |hA.eigenvalues i|
    rcases le_total 0 (hA.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

  · have disjoint : (diagonal p) * (diagonal q) = 0 := by
      rw [Matrix.diagonal_mul_diagonal]
      have each (i : ι) : p i * q i = 0 := by
        change max (hA.eigenvalues i) 0 * max (-hA.eigenvalues i) 0 = 0
        rcases le_total 0 (hA.eigenvalues i) with h | h
        · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
        · rw [max_eq_right h, zero_mul]
      simp only [each, Matrix.diagonal_zero]
    change (U * diagonal p * Uᴴ) * (U * diagonal q * Uᴴ) = 0
    calc
      _ = U * (diagonal p * (Uᴴ * U) * diagonal q) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hu, Matrix.mul_one, disjoint, Matrix.mul_zero, Matrix.zero_mul]

end Qatlib.Foundations.SpectralForms.Inertia
