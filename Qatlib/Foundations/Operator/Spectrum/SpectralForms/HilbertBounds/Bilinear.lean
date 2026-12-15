/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Spectrum.SpectralForms.HilbertBounds.RowBound

@[expose] public section

/-!
# The finite Hilbert bilinear form

For the finite matrix with entries `1 / (i + j + 1)`, the Schur row and column estimates
bound its bilinear form by π times the product of the Euclidean norms. This supplies the
finite majorant in [HoyerNeerbekShi2001], Lemma 6.
-/

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Finset

namespace Qatlib.Foundations.SpectralForms.HilbertBounds

/-- The `(i,j)` entry `1/(i+j+1)` of the truncated Hilbert matrix. -/
def hilbEntry (i j : ℕ) : ℝ := 1 / ((i:ℝ) + (j:ℝ) + 1)

/-- The Schur weight `1/sqrt(i+1/2)`. -/
def hilbWeight (i : ℕ) : ℝ := 1 / Real.sqrt ((i:ℝ) + 1/2)

/-- Hilbert-matrix entries are positive. -/
lemma hilbEntry_pos (i j : ℕ) : 0 < hilbEntry i j := by
  unfold hilbEntry
  positivity

/-- Schur weights are positive. -/
lemma hilbWeight_pos (i : ℕ) : 0 < hilbWeight i := by
  unfold hilbWeight
  positivity

/-- Schur row sums: `sum_j B_{ij} w_j <= pi * w_i` with the exact constant `pi`. -/
lemma hilb_row_sum (m : ℕ) (i : Fin m) :
    (∑ j : Fin m, hilbEntry i.val j.val * hilbWeight j.val)
      ≤ Real.pi * hilbWeight i.val := by
  have hk : 1 ≤ i.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h := hilbert_row_sum_le (m := m) (k := i.val + 1) hk
  have hL : (∑ j : Fin m, hilbEntry i.val j.val * hilbWeight j.val)
      = ∑ l ∈ range m,
          1 / ((((i.val + 1 : ℕ) : ℝ) + (l:ℝ)) * Real.sqrt ((l:ℝ) + 1/2)) := by
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => hilbEntry i.val l * hilbWeight l)]
    apply Finset.sum_congr rfl
    intro l _
    unfold hilbEntry hilbWeight
    rw [one_div, one_div, ← mul_inv]
    push_cast
    ring
  have hR : Real.pi / Real.sqrt ((((i.val + 1 : ℕ) : ℝ)) - 1/2)
      = Real.pi * hilbWeight i.val := by
    unfold hilbWeight
    have hc : (((i.val + 1 : ℕ) : ℝ)) - 1/2 = (i.val:ℝ) + 1/2 := by
      push_cast
      ring
    rw [hc, div_eq_mul_inv]
    simp
  rw [hL]
  calc (∑ l ∈ range m,
        1 / ((((i.val + 1 : ℕ) : ℝ) + (l:ℝ)) * Real.sqrt ((l:ℝ) + 1/2)))
      ≤ Real.pi / Real.sqrt ((((i.val + 1 : ℕ) : ℝ)) - 1/2) := h
    _ = Real.pi * hilbWeight i.val := hR

/-- Schur column sums, by symmetry of the Hilbert matrix. -/
lemma hilb_col_sum (m : ℕ) (j : Fin m) :
    (∑ i : Fin m, hilbEntry i.val j.val * hilbWeight i.val)
      ≤ Real.pi * hilbWeight j.val := by
  have hk : 1 ≤ j.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h := hilbert_row_sum_le (m := m) (k := j.val + 1) hk
  have hL : (∑ i : Fin m, hilbEntry i.val j.val * hilbWeight i.val)
      = ∑ l ∈ range m,
          1 / ((((j.val + 1 : ℕ) : ℝ) + (l:ℝ)) * Real.sqrt ((l:ℝ) + 1/2)) := by
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => hilbEntry l j.val * hilbWeight l)]
    apply Finset.sum_congr rfl
    intro l _
    unfold hilbEntry hilbWeight
    rw [one_div, one_div, ← mul_inv]
    push_cast
    ring
  have hR : Real.pi / Real.sqrt ((((j.val + 1 : ℕ) : ℝ)) - 1/2)
      = Real.pi * hilbWeight j.val := by
    unfold hilbWeight
    have hc : (((j.val + 1 : ℕ) : ℝ)) - 1/2 = (j.val:ℝ) + 1/2 := by
      push_cast
      ring
    rw [hc, div_eq_mul_inv]
    simp
  rw [hL]
  calc (∑ l ∈ range m,
        1 / ((((j.val + 1 : ℕ) : ℝ) + (l:ℝ)) * Real.sqrt ((l:ℝ) + 1/2)))
      ≤ Real.pi / Real.sqrt ((((j.val + 1 : ℕ) : ℝ)) - 1/2) := h
    _ = Real.pi * hilbWeight j.val := hR

/-- Weighted row sums: `sum_j B_{ij} (w_j/w_i) <= pi`. -/
lemma hilb_weighted_row (m : ℕ) (i : Fin m) :
    (∑ j : Fin m, hilbEntry i.val j.val * (hilbWeight j.val / hilbWeight i.val))
      ≤ Real.pi := by
  have hw : 0 < hilbWeight i.val := hilbWeight_pos i.val
  have h : (∑ j : Fin m, hilbEntry i.val j.val * (hilbWeight j.val / hilbWeight i.val))
      = (∑ j : Fin m, hilbEntry i.val j.val * hilbWeight j.val) * (hilbWeight i.val)⁻¹ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_eq_mul_inv]
    ring
  rw [h, ← div_eq_mul_inv, div_le_iff₀ hw]
  exact hilb_row_sum m i

/-- Weighted column sums: `sum_i B_{ij} (w_i/w_j) <= pi`. -/
lemma hilb_weighted_col (m : ℕ) (j : Fin m) :
    (∑ i : Fin m, hilbEntry i.val j.val * (hilbWeight i.val / hilbWeight j.val))
      ≤ Real.pi := by
  have hw : 0 < hilbWeight j.val := hilbWeight_pos j.val
  have h : (∑ i : Fin m, hilbEntry i.val j.val * (hilbWeight i.val / hilbWeight j.val))
      = (∑ i : Fin m, hilbEntry i.val j.val * hilbWeight i.val) * (hilbWeight j.val)⁻¹ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_eq_mul_inv]
    ring
  rw [h, ← div_eq_mul_inv, div_le_iff₀ hw]
  exact hilb_col_sum m j

/-- Weighted Young inequality for the Hilbert matrix: the weight ratio converts
`2|x||y|` into `x^2 + y^2`, which is what the Schur row and column sums bound. -/
lemma hilb_young (i j : ℕ) (x y : ℝ) :
    hilbEntry i j * |x| * |y| ≤
      (1/2) * (hilbEntry i j * (hilbWeight j / hilbWeight i) * x^2
             + hilbEntry i j * (hilbWeight i / hilbWeight j) * y^2) := by
  set t : ℝ := hilbWeight j / hilbWeight i with ht
  have htpos : 0 < t := div_pos (hilbWeight_pos j) (hilbWeight_pos i)
  have htne : t ≠ 0 := htpos.ne'
  have hkey : 2 * |x| * |y| ≤ t * x^2 + t⁻¹ * y^2 := by
    have hsq : 0 ≤ (t * |x| - |y|)^2 / t := div_nonneg (sq_nonneg _) htpos.le
    have hexp : (t * |x| - |y|)^2 / t = t * x^2 - 2 * |x| * |y| + t⁻¹ * y^2 := by
      have h1 : (t * |x| - |y|)^2 = t^2 * x^2 - 2 * t * |x| * |y| + y^2 := by
        rw [sub_sq, mul_pow, sq_abs, sq_abs]
        ring
      rw [h1]
      field_simp [htne]
    linarith [hsq, hexp]
  have hratio : hilbWeight i / hilbWeight j = t⁻¹ := by
    rw [ht, inv_div]
  calc hilbEntry i j * |x| * |y|
      = (hilbEntry i j / 2) * (2 * |x| * |y|) := by ring
    _ ≤ (hilbEntry i j / 2) * (t * x^2 + t⁻¹ * y^2) :=
        mul_le_mul_of_nonneg_left hkey (div_nonneg (le_of_lt (hilbEntry_pos i j)) (by norm_num))
    _ = (1/2) * (hilbEntry i j * (hilbWeight j / hilbWeight i) * x^2
             + hilbEntry i j * (hilbWeight i / hilbWeight j) * y^2) := by
        rw [hratio]
        simp only [ht]
        ring

/-- The Schur weighted bound for the truncated Hilbert matrix:
`|sum_{i,j} gamma_i B_{ij} delta_j| <= (pi/2) (|gamma|^2 + |delta|^2)`. -/
theorem hilbert_bilinear_budget (m : ℕ) (γ δ : Fin m → ℝ) :
    |∑ i : Fin m, ∑ k : Fin m, γ i * hilbEntry i.val k.val * δ k|
      ≤ Real.pi / 2 * ((∑ i : Fin m, (γ i)^2) + (∑ k : Fin m, (δ k)^2)) := by
  set X : ℝ := ∑ i : Fin m, ∑ k : Fin m, γ i * hilbEntry i.val k.val * δ k with hX
  have h1 : |X| ≤ ∑ i : Fin m, ∑ k : Fin m, hilbEntry i.val k.val * |γ i| * |δ k| := by
    rw [hX]
    refine le_trans (Finset.abs_sum_le_sum_abs
      (fun i : Fin m => ∑ k : Fin m, γ i * hilbEntry i.val k.val * δ k) univ) ?_
    apply Finset.sum_le_sum
    intro i _
    refine le_trans (Finset.abs_sum_le_sum_abs
      (fun k : Fin m => γ i * hilbEntry i.val k.val * δ k) univ) ?_
    apply Finset.sum_le_sum
    intro k _
    have hh : |hilbEntry i.val k.val| = hilbEntry i.val k.val :=
      abs_of_nonneg (le_of_lt (hilbEntry_pos i.val k.val))
    have hterm : |γ i * hilbEntry i.val k.val * δ k|
        = hilbEntry i.val k.val * |γ i| * |δ k| := by
      rw [abs_mul, abs_mul, hh]
      ring
    exact le_of_eq hterm
  have h2 : (∑ i : Fin m, ∑ k : Fin m, hilbEntry i.val k.val * |γ i| * |δ k|)
      ≤ (1/2) * (∑ i : Fin m, ∑ k : Fin m,
          (hilbEntry i.val k.val * (hilbWeight k.val / hilbWeight i.val) * (γ i)^2
           + hilbEntry i.val k.val * (hilbWeight i.val / hilbWeight k.val) * (δ k)^2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    exact hilb_young i.val k.val (γ i) (δ k)
  have h3 : (∑ i : Fin m, ∑ k : Fin m,
        (hilbEntry i.val k.val * (hilbWeight k.val / hilbWeight i.val) * (γ i)^2
         + hilbEntry i.val k.val * (hilbWeight i.val / hilbWeight k.val) * (δ k)^2))
      ≤ Real.pi * (∑ i : Fin m, (γ i)^2) + Real.pi * (∑ k : Fin m, (δ k)^2) := by
    simp_rw [Finset.sum_add_distrib]
    apply add_le_add
    · calc (∑ i : Fin m, ∑ k : Fin m,
            hilbEntry i.val k.val * (hilbWeight k.val / hilbWeight i.val) * (γ i)^2)
          = ∑ i : Fin m, (γ i)^2 *
              (∑ k : Fin m, hilbEntry i.val k.val * (hilbWeight k.val / hilbWeight i.val)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
        _ ≤ ∑ i : Fin m, (γ i)^2 * Real.pi := by
              apply Finset.sum_le_sum
              intro i _
              exact mul_le_mul_of_nonneg_left (hilb_weighted_row m i) (sq_nonneg _)
        _ = Real.pi * (∑ i : Fin m, (γ i)^2) := by
              rw [← Finset.sum_mul]
              ring
    · calc (∑ i : Fin m, ∑ k : Fin m,
            hilbEntry i.val k.val * (hilbWeight i.val / hilbWeight k.val) * (δ k)^2)
          = ∑ i : Fin m, ∑ k : Fin m,
              (δ k)^2 * (hilbEntry i.val k.val * (hilbWeight i.val / hilbWeight k.val)) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro k _
              ring
        _ = ∑ k : Fin m, ∑ i : Fin m,
              (δ k)^2 * (hilbEntry i.val k.val * (hilbWeight i.val / hilbWeight k.val)) :=
              Finset.sum_comm
        _ = ∑ k : Fin m, (δ k)^2 *
              (∑ i : Fin m, hilbEntry i.val k.val * (hilbWeight i.val / hilbWeight k.val)) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.mul_sum]
        _ ≤ ∑ k : Fin m, (δ k)^2 * Real.pi := by
              apply Finset.sum_le_sum
              intro k _
              exact mul_le_mul_of_nonneg_left (hilb_weighted_col m k) (sq_nonneg _)
        _ = Real.pi * (∑ k : Fin m, (δ k)^2) := by
              rw [← Finset.sum_mul]
              ring
  calc |X| ≤ ∑ i : Fin m, ∑ k : Fin m, hilbEntry i.val k.val * |γ i| * |δ k| := h1
    _ ≤ (1/2) * (∑ i : Fin m, ∑ k : Fin m,
          (hilbEntry i.val k.val * (hilbWeight k.val / hilbWeight i.val) * (γ i)^2
           + hilbEntry i.val k.val * (hilbWeight i.val / hilbWeight k.val) * (δ k)^2)) := h2
    _ ≤ (1/2) * (Real.pi * (∑ i : Fin m, (γ i)^2) + Real.pi * (∑ k : Fin m, (δ k)^2)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = Real.pi / 2 * ((∑ i : Fin m, (γ i)^2) + (∑ k : Fin m, (δ k)^2)) := by ring

/-- The Hilbert bilinear bound used by Lemma 7, Lemma 8 and Lemma 10:
`|sum_{i,j} gamma_i B_{ij} delta_j| <= pi * ||gamma||_2 * ||delta||_2`.
The Schur budget is homogeneous, so rescaling `gamma -> t gamma`, `delta -> delta/t`
and minimising over `t > 0` turns its `(pi/2)(||gamma||^2 + ||delta||^2)` into
the product bound; this is Choi's Lemma 6 as used by the paper. -/
theorem hilbert_bilinear_norm (m : ℕ) (γ δ : Fin m → ℝ) :
    |∑ i : Fin m, ∑ k : Fin m, γ i * hilbEntry i.val k.val * δ k|
      ≤ Real.pi * Real.sqrt (∑ i : Fin m, (γ i)^2)
        * Real.sqrt (∑ k : Fin m, (δ k)^2) := by
  set a : ℝ := Real.sqrt (∑ i : Fin m, (γ i)^2) with ha
  set b : ℝ := Real.sqrt (∑ k : Fin m, (δ k)^2) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ∑ i : Fin m, (γ i)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hb2 : b ^ 2 = ∑ k : Fin m, (δ k)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
  rcases eq_or_lt_of_le ha0 with hae | hap
  · have hsum0 : ∑ i : Fin m, (γ i)^2 = 0 := by rw [← ha2, ← hae]; ring
    have hγ0 : ∀ i, γ i = 0 := by
      intro i
      have hle : (γ i)^2 ≤ ∑ j : Fin m, (γ j)^2 :=
        Finset.single_le_sum (f := fun j => (γ j)^2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      have hz : (γ i)^2 = 0 := by
        rw [hsum0] at hle
        exact le_antisymm hle (sq_nonneg _)
      exact sq_eq_zero_iff.mp hz
    have hX0 : (∑ i : Fin m, ∑ k : Fin m, γ i * hilbEntry i.val k.val * δ k) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [hγ0 i]
    rw [hX0, ← hae]
    simp
  · rcases eq_or_lt_of_le hb0 with hbe | hbp
    · have hsum0 : ∑ k : Fin m, (δ k)^2 = 0 := by rw [← hb2, ← hbe]; ring
      have hδ0 : ∀ k, δ k = 0 := by
        intro k
        have hle : (δ k)^2 ≤ ∑ j : Fin m, (δ j)^2 :=
          Finset.single_le_sum (f := fun j => (δ j)^2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ k)
        have hz : (δ k)^2 = 0 := by
          rw [hsum0] at hle
          exact le_antisymm hle (sq_nonneg _)
        exact sq_eq_zero_iff.mp hz
      have hX0 : (∑ i : Fin m, ∑ k : Fin m, γ i * hilbEntry i.val k.val * δ k) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro k _
        simp [hδ0 k]
      rw [hX0, ← hbe]
      simp
    · set t : ℝ := Real.sqrt (b / a) with ht
      have htpos : 0 < t := Real.sqrt_pos.2 (div_pos hbp hap)
      have ht2 : t ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb0 ha0)
      have hbb := hilbert_bilinear_budget m (fun i => t * γ i) (fun k => δ k / t)
      have hL : (∑ i : Fin m, ∑ k : Fin m,
            (t * γ i) * hilbEntry i.val k.val * (δ k / t))
          = ∑ i : Fin m, ∑ k : Fin m, γ i * hilbEntry i.val k.val * δ k := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        field_simp [htpos.ne']
      have hsumγ : (∑ i : Fin m, (t * γ i)^2) = t ^ 2 * ∑ i : Fin m, (γ i)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hsumδ : (∑ k : Fin m, (δ k / t)^2) = (t ^ 2)⁻¹ * ∑ k : Fin m, (δ k)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        field_simp [htpos.ne']
      rw [hL, hsumγ, hsumδ] at hbb
      have ht2a : t ^ 2 * (∑ i : Fin m, (γ i)^2) = a * b := by
        rw [← ha2, ht2]
        field_simp [hap.ne']
      have ht2b : (t ^ 2)⁻¹ * (∑ k : Fin m, (δ k)^2) = a * b := by
        rw [← hb2, ht2]
        field_simp [hap.ne', hbp.ne']
      rw [ht2a, ht2b] at hbb
      have hfin : Real.pi / 2 * (a * b + a * b) = Real.pi * a * b := by ring
      rw [hfin] at hbb
      exact hbb

/-- Quadratic form of the Schur bound: `|sum_{i,j} gamma_i B_{ij} gamma_j|`
is at most `pi * sum_i gamma_i^2`, the input used by Lemma 8. -/
theorem hilbert_quadratic_budget (m : ℕ) (γ : Fin m → ℝ) :
    |∑ i : Fin m, ∑ k : Fin m, γ i * hilbEntry i.val k.val * γ k|
      ≤ Real.pi * ∑ i : Fin m, (γ i)^2 := by
  have h := hilbert_bilinear_budget m γ γ
  have h2 : Real.pi / 2 * ((∑ i : Fin m, (γ i)^2) + (∑ k : Fin m, (γ k)^2))
      = Real.pi * ∑ i : Fin m, (γ i)^2 := by ring
  rwa [h2] at h

end Qatlib.Foundations.SpectralForms.HilbertBounds
