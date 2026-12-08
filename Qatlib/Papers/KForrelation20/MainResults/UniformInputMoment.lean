/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KForrelation20.MainResults.InputDistribution
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend

/-!
# The uniform-input half of Theorem 3.1

In [Bansal and Sinha, *k-Forrelation Optimally Separates Quantum and Classical
Query Complexity*, arXiv:2008.07003v3](https://arxiv.org/html/2008.07003v3),
the distribution p₀ of Figure 1 is uniform on sign inputs. The coordinate
characters of two distinct paths are orthogonal on this cube. For a flat
normalized Hadamard matrix, the exact second moment is the reciprocal of the
matrix dimension, for every positive number of blocks.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Qatlib.Papers.KForrelation20.MainResults

namespace Qatlib.Papers.KForrelation20.MainResults

noncomputable section

variable {N k : ℕ}

/-- The sign character picked out by a path through the input blocks. -/
def pathCharacter (p : Fin k → Fin N) (z : Fin k → Fin N → Bool) : ℝ :=
  ∏ j, toSign (z j (p j))

/-- Sign characters for different paths are orthogonal under the uniform
counting measure. The diagonal is the cardinality of the input cube. -/
theorem sum_pathCharacter_mul (p q : Fin k → Fin N) :
    ∑ z : Fin k → Fin N → Bool, pathCharacter p z * pathCharacter q z =
      if p = q then (2 : ℝ) ^ (k * N) else 0 := by
  simp only [pathCharacter, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ j : Fin k, ∑ s : Fin N → Bool, toSign (s (p j)) * toSign (s (q j)) :=
      (Fintype.prod_sum (κ := fun _ : Fin k => Fin N → Bool)
        (fun j s => toSign (s (p j)) * toSign (s (q j)))).symm
    _ = _ := by
      simp only [sum_toSign_mul]
      by_cases hpq : p = q
      · subst q
        simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        rw [Nat.mul_comm N k]
      · rw [ite_eq_right hpq]
        have hdiffer : ∃ j, p j ≠ q j := by
          by_contra! h
          exact hpq (funext h)
        obtain ⟨j, hj⟩ := hdiffer
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem sum_weighted_path_square (w : (Fin k → Fin N) → ℝ) :
    ∑ z : Fin k → Fin N → Bool, (∑ p, w p * pathCharacter p z) ^ 2 =
      (2 : ℝ) ^ (k * N) * ∑ p, w p ^ 2 := by
  have hexpand (z : Fin k → Fin N → Bool) :
      (∑ p, w p * pathCharacter p z) ^ 2 =
        ∑ p, ∑ q, (w p * w q) * (pathCharacter p z * pathCharacter q z) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  simp only [hexpand]
  rw [Finset.sum_comm]
  calc
    _ = ∑ p, ∑ q, ∑ z : Fin k → Fin N → Bool,
        (w p * w q) * (pathCharacter p z * pathCharacter q z) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ p, ∑ q, (w p * w q) * (if p = q then (2 : ℝ) ^ (k * N) else 0) := by
      simp_rw [← Finset.mul_sum, sum_pathCharacter_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      simp [mul_ite, Finset.sum_ite_eq, pow_two, mul_comm]

/-- The product of the matrix entries along the consecutive path steps. -/
private def pathWeight (H : Matrix (Fin N) (Fin N) ℝ) (p : Fin k → Fin N) : ℝ :=
  ∏ j : Fin k, if h : (j : ℕ) + 1 < k then H (p j) (p ⟨(j : ℕ) + 1, h⟩) else 1

private theorem pathWeight_sq {m : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹) (p : Fin (m + 1) → Fin N) :
    pathWeight H p ^ 2 = ((N : ℝ)⁻¹) ^ m := by
  unfold pathWeight
  rw [← Finset.prod_pow, Fin.prod_univ_castSucc]
  have hlast : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) + 1 < m + 1 := Nat.lt_irrefl _
  rw [dite_eq_right hlast, one_pow, mul_one]
  calc
    _ = ∏ _ : Fin m, (N : ℝ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro j _
      have hj : (j.castSucc : ℕ) + 1 < m + 1 := Nat.succ_lt_succ j.isLt
      rw [dite_eq_left hj, hH]
    _ = _ := by simp

/-- The sum of the squared k-Forrelation values over every sign input is
2^(k*N)/N, for all positive dimensions and block counts. -/
theorem uniform_forrK_sum_sq (hN : 0 < N) (hk : 0 < k) (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹) :
    ∑ z : Fin k → Fin N → Bool, forrK k H z ^ 2 = (2 : ℝ) ^ (k * N) / N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hform (z : Fin (m + 1) → Fin N → Bool) :
      forrK (m + 1) H z = (N : ℝ)⁻¹ * ∑ p, pathWeight H p * pathCharacter p z := by
    unfold forrK pathWeight pathCharacter
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hweights : (∑ p : Fin (m + 1) → Fin N, pathWeight H p ^ 2) = (N : ℝ) := by
    rw [show (∑ p : Fin (m + 1) → Fin N, pathWeight H p ^ 2) =
        ∑ _ : Fin (m + 1) → Fin N, ((N : ℝ)⁻¹) ^ m from
      Finset.sum_congr rfl fun p _ => pathWeight_sq H hH p]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, pow_succ, inv_pow]
    rw [mul_comm ((N : ℝ) ^ m) (N : ℝ), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hN'), mul_one]
  simp only [hform, mul_pow, ← Finset.mul_sum, sum_weighted_path_square, hweights]
  field_simp

private theorem signCube_card :
    (Fintype.card (Fin k → Fin N → Bool) : ℝ) = (2 : ℝ) ^ (k * N) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, Nat.mul_comm]

/-- Theorem 3.1, p₀ half, with the uniform probability written as the ratio of
the cardinality of the 0-input region to the cardinality of the sign cube. -/
theorem theorem3_1_p0_uniform (hN : 0 < N) (hk : 0 < k) (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹) {δ : ℝ} (hδ : 0 < δ) :
    1 - 4 / (δ ^ 2 * (N : ℝ)) ≤
      ((Finset.univ.filter (fun z : Fin k → Fin N → Bool => |forrK k H z| ≤ δ / 2)).card : ℝ) /
        Fintype.card (Fin k → Fin N → Bool) := by
  let C : ℝ := (2 : ℝ) ^ (k * N)
  have hC : 0 < C := by unfold C; positivity
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hhalf : 0 < δ / 2 := by positivity
  let B : Finset (Fin k → Fin N → Bool) := Finset.univ.filter (fun z => δ / 2 ≤ |forrK k H z|)
  let A : Finset (Fin k → Fin N → Bool) := Finset.univ.filter (fun z => |forrK k H z| < δ / 2)
  let G : Finset (Fin k → Fin N → Bool) := Finset.univ.filter (fun z => |forrK k H z| ≤ δ / 2)
  have hbad : (B.card : ℝ) ≤ 4 / (δ ^ 2 * (N : ℝ)) * C := by
    have h := card_filter_le_sum_sq (forrK k H) hhalf
    rw [uniform_forrK_sum_sq hN hk H hH] at h
    change (B.card : ℝ) ≤ (C / (N : ℝ)) / (δ / 2) ^ 2 at h
    exact h.trans_eq (by field_simp; ring)
  have hpartition : (B.card : ℝ) + (A.card : ℝ) = C := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun z : Fin k → Fin N → Bool => δ / 2 ≤ |forrK k H z|)
    simp only [not_le] at h
    change B.card + A.card = Fintype.card (Fin k → Fin N → Bool) at h
    change (B.card : ℝ) + (A.card : ℝ) = (2 : ℝ) ^ (k * N)
    rw [← signCube_card]
    exact_mod_cast h
  have hsub : A ⊆ G := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.le⟩
  have hcard : (A.card : ℝ) ≤ G.card := by exact_mod_cast Finset.card_le_card hsub
  change 1 - 4 / (δ ^ 2 * (N : ℝ)) ≤ (G.card : ℝ) / Fintype.card (Fin k → Fin N → Bool)
  rw [signCube_card]
  apply (le_div_iff₀ hC).2
  linarith only [hbad, hpartition, hcard]

end
end Qatlib.Papers.KForrelation20.MainResults
