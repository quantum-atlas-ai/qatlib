/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.CircleWeights

@[expose] public section

/-!
# Recovering cyclic ordered-search weights from a symmetric matrix

[ChildsLee2008], Section 4 ([arXiv:0708.3396v1](https://arxiv.org/abs/0708.3396v1)),
parametrizes the symmetric, translation-invariant ordered-search matrices by their
cyclic-distance weights. Translation moves the first label to the origin, and
symmetry identifies the two possible labels at a given distance.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- Read the weight at a valid distance from the origin row, extending it by zero. -/
def circleWeightAt (n : ℕ) (hn : 0 < n) (K : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (i : ℕ) : ℝ :=
  if h : i ≤ n then K (circleOrigin hn) ⟨i, by omega⟩ else 0

/-- At any valid distance the extracted weight is the corresponding origin-row entry. -/
theorem circle_weight_at_of_le (n : ℕ) (hn : 0 < n)
    (K : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (i : ℕ) (h : i ≤ n) :
    circleWeightAt n hn K i = K (circleOrigin hn) ⟨i, by omega⟩ := by
  rw [circleWeightAt, dite_eq_left h]

/-- At the origin, cyclic distance is the shorter of the two lengths to the label. -/
private theorem circle_distance_origin {n : ℕ} (hn : 0 < n) (y : Fin (2 * n)) :
    circleDistance (circleOrigin hn) y = min y.val (2 * n - y.val) := by
  change min (Nat.dist 0 y.val) (2 * n - Nat.dist 0 y.val) = _
  rw [Nat.dist_zero_left]

/-- The inverse translate of the origin specifies the shift that sends a label there. -/
private theorem circle_shift_to_origin {n : ℕ} (hn : 0 < n) (x : Fin (2 * n)) :
    circleShift ((circleShift x).symm (circleOrigin hn)) x = circleOrigin hn := by
  rw [circle_shift_comm]
  exact (circleShift x).apply_symm_apply (circleOrigin hn)

/-- The two labels at a given cyclic distance have the same origin-row entry. -/
private theorem origin_entry_by_distance (n : ℕ) (hn : 0 < n)
    (K : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hsymm : K.IsSymm)
    (hshift : ∀ j x y, K (circleShift j x) (circleShift j y) = K x y)
    (y : Fin (2 * n)) :
    K (circleOrigin hn) y = circleWeightAt n hn K (circleDistance (circleOrigin hn) y) := by
  have hy := y.isLt
  by_cases hnear : y.val ≤ n
  · have hd : circleDistance (circleOrigin hn) y = y.val := by
      rw [circle_distance_origin, min_eq_left (by omega)]
    simpa only [hd] using (circle_weight_at_of_le n hn K y.val hnear).symm
  · let reflected : Fin (2 * n) := ⟨2 * n - y.val, by omega⟩
    have hvalid : 2 * n - y.val ≤ n := by omega
    have hd : circleDistance (circleOrigin hn) y = 2 * n - y.val := by
      rw [circle_distance_origin, min_eq_right (by omega)]
    rw [hd, circle_weight_at_of_le n hn K _ hvalid]
    change K (circleOrigin hn) y = K (circleOrigin hn) reflected
    have hturnOrigin : circleShift reflected (circleOrigin hn) = reflected := by
      apply Fin.ext
      rw [circle_shift_val]
      change (0 + reflected.val) % (2 * n) = reflected.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt reflected.isLt]
    have hturnLabel : circleShift reflected y = circleOrigin hn := by
      apply Fin.ext
      rw [circle_shift_val]
      change (y.val + (2 * n - y.val)) % (2 * n) = 0
      rw [show y.val + (2 * n - y.val) = 2 * n by omega, Nat.mod_self]
    calc
      K (circleOrigin hn) y = K (circleShift reflected (circleOrigin hn))
        (circleShift reflected y) := (hshift reflected (circleOrigin hn) y).symm
      _ = K (circleOrigin hn) reflected := by
        rw [hturnOrigin, hturnLabel, hsymm.apply (circleOrigin hn) reflected]

/-- A real symmetric, translation-invariant matrix with zero diagonal equals the cyclic
matrix of the weights extracted from its origin row. -/
theorem eq_cyclic_weights (n : ℕ) (hn : 0 < n)
    (K : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hsymm : K.IsSymm)
    (hshift : ∀ j x y, K (circleShift j x) (circleShift j y) = K x y)
    (hdiag : ∀ x, K x x = 0) :
    K = cyclicWeights n (circleWeightAt n hn K) := by
  ext x y
  by_cases hxy : x = y
  · subst y
    rw [hdiag, cyclic_weights_diagonal]
  · let j := (circleShift x).symm (circleOrigin hn)
    have hx : circleShift j x = circleOrigin hn := circle_shift_to_origin hn x
    have hd : circleDistance (circleOrigin hn) (circleShift j y) = circleDistance x y := by
      rw [← hx, circle_distance_shift]
    calc
      K x y = K (circleOrigin hn) (circleShift j y) := by
        rw [← hx, hshift]
      _ = circleWeightAt n hn K (circleDistance x y) := by
        rw [origin_entry_by_distance n hn K hsymm hshift, hd]
      _ = cyclicWeights n (circleWeightAt n hn K) x y := by
        rw [cyclicWeights, ite_eq_right hxy]

/-- The cyclic-distance weights may be chosen to vanish at zero and above `n`.
If the matrix has nonnegative entries, these extracted weights are nonnegative. -/
theorem exists_cyclic_weights (n : ℕ) (hn : 0 < n)
    (K : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hsymm : K.IsSymm)
    (hshift : ∀ j x y, K (circleShift j x) (circleShift j y) = K x y)
    (hdiag : ∀ x, K x x = 0) :
    ∃ γ : ℕ → ℝ, K = cyclicWeights n γ ∧ γ 0 = 0 ∧
      (∀ i, n < i → γ i = 0) ∧ ((∀ x y, 0 ≤ K x y) → ∀ i, 0 ≤ γ i) := by
  refine ⟨circleWeightAt n hn K, eq_cyclic_weights n hn K hsymm hshift hdiag, ?_, ?_, ?_⟩
  · rw [circle_weight_at_of_le n hn K 0 (Nat.zero_le n)]
    exact hdiag (circleOrigin hn)
  · intro i hi
    rw [circleWeightAt, dite_eq_right (not_le_of_gt hi)]
  · intro hnonneg i
    unfold circleWeightAt
    split
    · exact hnonneg _ _
    · exact le_rfl

/-- Only the source weights at distances from one through `n` are needed for
entrywise nonnegativity of the cyclic matrix. -/
theorem cyclic_weights_nonneg_of_range {n : ℕ} (hn : 0 < n) (γ : ℕ → ℝ)
    (h : ∀ i, 0 < i → i ≤ n → 0 ≤ γ i) (x y : Fin (2 * n)) :
    0 ≤ cyclicWeights n γ x y := by
  by_cases hxy : x = y
  · subst y
    rw [cyclic_weights_diagonal]
  · let j := (circleShift x).symm (circleOrigin hn)
    let z := circleShift j y
    have hx : circleShift j x = circleOrigin hn := circle_shift_to_origin hn x
    have hd : circleDistance x y = min z.val (2 * n - z.val) := by
      rw [← circle_distance_shift j x y, hx, circle_distance_origin]
    have hz := z.isLt
    have hpos : 0 < z.val := by
      apply Nat.pos_of_ne_zero
      intro heq
      have hzero : z = circleOrigin hn := Fin.ext heq
      exact hxy ((circleShift j).injective (hx.trans hzero.symm))
    have hdistpos : 0 < min z.val (2 * n - z.val) := lt_min hpos (by omega)
    have hdistle : min z.val (2 * n - z.val) ≤ n := by
      by_cases hleft : z.val ≤ n
      · exact (min_le_left _ _).trans hleft
      · exact (min_le_right _ _).trans (by omega)
    rw [cyclicWeights, ite_eq_right hxy, hd]
    exact h _ hdistpos hdistle

end Qatlib.Papers.AdversarySrch07.AdversarySdp
