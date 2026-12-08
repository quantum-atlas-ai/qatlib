/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.NatAbs

@[expose] public section

/-!
# Trace pairing for the ordered-search Toeplitz matrix

[ChildsLee2008], Section 4 ([arXiv:0708.3396v1](https://arxiv.org/abs/0708.3396v1)),
uses upper-diagonal sums in the dual constraints. Pairing the primal Toeplitz matrix
with a real symmetric dual matrix counts the diagonal once and every other upper
diagonal twice.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

open Qatlib.Papers.AdversarySrch07.AdversarySdp (diagSum)
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound (toeplitz)

/-- Upper-triangular entries, indexed by diagonal offset and position along that diagonal. -/
private def upperDiagonalEquiv (n : ℕ) :
    (Σ d : Fin n, Fin (n - d.val)) ≃ {p : Fin n × Fin n // p.1 ≤ p.2} where
  toFun p := ⟨(⟨p.2.val, by have := p.2.isLt; omega⟩,
    ⟨p.2.val + p.1.val, by have := p.2.isLt; omega⟩), by simp⟩
  invFun p := ⟨⟨p.val.2.val - p.val.1.val, by have := p.val.2.isLt; omega⟩,
    ⟨p.val.1.val, by
      change p.val.1.val < n - (p.val.2.val - p.val.1.val)
      have hj := p.val.2.isLt
      have hij : p.val.1.val ≤ p.val.2.val := p.property
      omega⟩⟩
  left_inv := by
    rintro ⟨d, j⟩
    have hd : j.val + d.val - j.val = d.val := by omega
    apply Sigma.ext
    · exact Fin.ext hd
    · exact (Fin.heq_ext_iff (congrArg (n - ·) hd)).2 rfl
  right_inv := by
    rintro ⟨⟨i, j⟩, hij⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change i.val + (j.val - i.val) = j.val
      change i.val ≤ j.val at hij
      omega

/-- A symmetric sum over pairs counts each diagonal entry once and each strictly upper
entry twice. -/
private theorem sum_symmetric_upper {n : ℕ} (f : Fin n × Fin n → ℝ)
    (hsym : ∀ i j, f (i, j) = f (j, i)) :
    (∑ p, f p) = ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2},
      (if p.val.1 = p.val.2 then 1 else 2) * f p.val := by
  let w (p : Fin n × Fin n) : ℝ := (if p.1 = p.2 then 1 else 2) * f p
  let g (p : Fin n × Fin n) : ℝ := if p.1 ≤ p.2 then w p else 0
  have hpair (p : Fin n × Fin n) : g p + g p.swap = 2 * f p := by
    obtain ⟨i, j⟩ := p
    by_cases heq : i = j
    · subst j
      simp [g, w]
      ring
    by_cases hle : i ≤ j
    · have hgt : ¬j ≤ i := not_le_of_gt (lt_of_le_of_ne hle heq)
      simp [g, w, hle, hgt, heq]
    · have hge : j ≤ i := le_of_not_ge hle
      simp [g, w, hle, hge, Ne.symm heq, (hsym i j).symm]
  have hswap : (∑ p : Fin n × Fin n, g p.swap) = ∑ p, g p :=
    (Equiv.prodComm (Fin n) (Fin n)).sum_comp g
  have htwice : 2 * (∑ p, f p) = 2 * ∑ p, g p := by
    calc
      _ = ∑ p, 2 * f p := Finset.mul_sum _ _ _
      _ = ∑ p : Fin n × Fin n, (g p + g p.swap) :=
        Finset.sum_congr rfl fun p _ => (hpair p).symm
      _ = _ := by rw [Finset.sum_add_distrib, hswap]; ring
  have hsum : (∑ p, f p) = ∑ p, g p := by linarith
  calc
    _ = ∑ p, g p := hsum
    _ = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2), w p :=
      (Finset.sum_filter (fun p : Fin n × Fin n => p.1 ≤ p.2) w).symm
    _ = _ := by
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin n × Fin n)))
          (p := fun p => p.1 ≤ p.2) w).symm

/-- The Toeplitz trace pairing uses the main diagonal once and the other upper diagonals twice,
with the weight `γ (i + 1)` paired with offset `n - (i + 1)`. This is the pairing for the dual
constraints of [ChildsLee2008], Section 4. -/
theorem trace_toeplitz_pairing (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    (toeplitz n γ * M).trace = γ n * diagSum M 0 +
      2 * ∑ i ∈ Finset.range (n - 1), γ (i + 1) * diagSum M (n - (i + 1)) := by
  let entry (p : Fin n × Fin n) : ℝ := toeplitz n γ p.1 p.2 * M p.1 p.2
  let weight (p : Fin n × Fin n) : ℝ := (if p.1 = p.2 then 1 else 2) * entry p
  let contribution (d : ℕ) : ℝ := (if d = 0 then 1 else 2) * (γ (n - d) * diagSum M d)
  have hsym (i j : Fin n) : entry (i, j) = entry (j, i) := by
    dsimp [entry, toeplitz]
    rw [hM.apply j i, show (↑i.val : ℤ) - j.val = -((↑j.val : ℤ) - i.val) by ring,
      Int.natAbs_neg]
  have hdiagonal (d : Fin n) (j : Fin (n - d.val)) :
      weight (upperDiagonalEquiv n ⟨d, j⟩).val =
        (if d.val = 0 then 1 else 2) * γ (n - d.val) *
          M ⟨j.val, by have := j.isLt; omega⟩ ⟨j.val + d.val, by have := j.isLt; omega⟩ := by
    have hdiff : Int.natAbs ((↑j.val : ℤ) - (↑(j.val + d.val) : ℤ)) = d.val := by
      rw [Int.natAbs_natCast_sub_natCast_of_le (Nat.le_add_right _ _)]
      omega
    have heq : j.val = j.val + d.val ↔ d.val = 0 := by omega
    simp only [weight, upperDiagonalEquiv, Equiv.coe_fn_mk, entry, toeplitz, hdiff,
      ← Fin.val_inj, heq]
    ring
  have hsplit :
      (∑ d ∈ Finset.range n, contribution d) =
        contribution 0 + ∑ i ∈ Finset.range (n - 1), contribution (i + 1) := by
    have hn' : n = n - 1 + 1 := by omega
    calc
      _ = ∑ d ∈ Finset.range (n - 1 + 1), contribution d :=
        congrArg (fun m => ∑ d ∈ Finset.range m, contribution d) hn'
      _ = _ := (Finset.sum_range_succ' contribution (n - 1)).trans (add_comm _ _)
  have hreflect :
      (∑ i ∈ Finset.range (n - 1), γ (n - (i + 1)) * diagSum M (i + 1)) =
        ∑ i ∈ Finset.range (n - 1), γ (i + 1) * diagSum M (n - (i + 1)) := by
    rw [← Finset.sum_range_reflect (fun i => γ (n - (i + 1)) * diagSum M (i + 1)) (n - 1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hoff : n - 1 - 1 - i + 1 = n - (i + 1) := by omega
    have hidx : n - (n - (i + 1)) = i + 1 := by omega
    rw [hoff, hidx]
  calc
    (toeplitz n γ * M).trace = ∑ p, entry p := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [entry]
      rw [hM.apply i j]
    _ = ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, weight p.val :=
      sum_symmetric_upper entry hsym
    _ = ∑ p : Σ d : Fin n, Fin (n - d.val), weight (upperDiagonalEquiv n p).val :=
      ((upperDiagonalEquiv n).sum_comp (fun p => weight p.val)).symm
    _ = ∑ d : Fin n, contribution d.val := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro d _
      simp_rw [hdiagonal]
      rw [← Finset.mul_sum]
      simp only [contribution, diagSum, mul_assoc]
    _ = ∑ d ∈ Finset.range n, contribution d := Fin.sum_univ_eq_sum_range contribution n
    _ = contribution 0 + ∑ i ∈ Finset.range (n - 1), contribution (i + 1) := hsplit
    _ = _ := by
      simp only [contribution, Nat.sub_zero, ite_true, one_mul, Nat.add_one_ne_zero, ite_false]
      rw [← Finset.mul_sum, hreflect]

end Qatlib.Papers.AdversarySrch07.AdversarySdp
