/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.CircleEncoding
public import Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound.OptimalAdversary
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Nat.Dist

@[expose] public section

/-!
# The cyclic ordered-search matrix and its query masks

[ChildsLee2008], Section 4 ([arXiv:0708.3396v1](https://arxiv.org/abs/0708.3396v1)),
uses one weight for each cyclic distance. The row sum is the primal objective. For the
reference coordinate, the same-half blocks of the query-masked matrix vanish, and each
opposite-half block is the source Toeplitz matrix. A cyclic shift reduces any coordinate
to the reference coordinate.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

open Qatlib.Concepts.GramQueryCore.LowerBoundTools (sourceAlphabetDelta)
open Qatlib.Papers.AdversarySrch07.MainResults (ospInput ospDelta)
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound (objective toeplitz)
open Qatlib.Papers.AdversarySrch07.MainResults (circleAddressEquiv firstHalf secondHalf)

/-- The shorter distance around the circle, expressed in terms of the ordinary absolute gap. -/
def circleDistance {n : ℕ} (x y : Fin (2 * n)) : ℕ :=
  min (Nat.dist x.val y.val) (2 * n - Nat.dist x.val y.val)

/-- The reference query coordinate at zero. -/
def circleOrigin {n : ℕ} (hn : 0 < n) : Fin (2 * n) :=
  ⟨0, by omega⟩

/-- Translating the cyclic input labels by the query coordinate. -/
def circleShift {n : ℕ} (j : Fin (2 * n)) : Equiv.Perm (Fin (2 * n)) :=
  letI : NeZero (2 * n) := ⟨(Nat.zero_lt_of_lt j.isLt).ne'⟩
  Equiv.addRight j

/-- The cyclic shift acts by modular addition on the natural labels. -/
theorem circle_shift_val {n : ℕ} (j x : Fin (2 * n)) :
    (circleShift j x).val = (x.val + j.val) % (2 * n) := rfl

/-- Cyclic translation commutes with exchanging the summands. -/
theorem circle_shift_comm {n : ℕ} (j x : Fin (2 * n)) :
    circleShift j x = circleShift x j := by
  apply Fin.ext
  simp only [circle_shift_val, Nat.add_comm]

/-- Exchanging the two labels preserves their cyclic distance. -/
theorem circle_distance_comm {n : ℕ} (x y : Fin (2 * n)) :
    circleDistance x y = circleDistance y x := by
  simp only [circleDistance, Nat.dist_comm]

/-- Removing one full turn computes a residue below the second full turn. -/
private theorem mod_one_wrap {n a : ℕ} (hlo : 2 * n ≤ a) (hhi : a < 4 * n) :
    a % (2 * n) = a - 2 * n := by
  rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega : a - 2 * n < 2 * n)]

/-- A common translation preserves cyclic distance when the original labels are ordered. -/
private theorem circle_distance_shift_of_le {n : ℕ} (j x y : Fin (2 * n))
    (hxy : x.val ≤ y.val) :
    circleDistance (circleShift j x) (circleShift j y) = circleDistance x y := by
  have hx := x.isLt
  have hy := y.isLt
  have hj := j.isLt
  unfold circleDistance
  rw [Nat.dist_eq_sub_of_le hxy, circle_shift_val, circle_shift_val]
  set a := x.val + j.val
  set b := y.val + j.val
  have horder : a ≤ b := by omega
  have ha4 : a < 4 * n := by omega
  have hb4 : b < 4 * n := by omega
  by_cases hb : b < 2 * n
  · rw [Nat.mod_eq_of_lt (by omega : a < 2 * n), Nat.mod_eq_of_lt hb,
      Nat.dist_eq_sub_of_le horder, show b - a = y.val - x.val by omega]
  by_cases ha : a < 2 * n
  · rw [Nat.mod_eq_of_lt ha, mod_one_wrap (by omega : 2 * n ≤ b) hb4,
      Nat.dist_eq_sub_of_le_right (by omega : b - 2 * n ≤ a)]
    rw [show a - (b - 2 * n) = 2 * n - (y.val - x.val) by omega,
      show 2 * n - (2 * n - (y.val - x.val)) = y.val - x.val by omega, min_comm]
  · rw [mod_one_wrap (by omega : 2 * n ≤ a) ha4, mod_one_wrap (by omega : 2 * n ≤ b) hb4,
      Nat.dist_eq_sub_of_le (by omega : a - 2 * n ≤ b - 2 * n),
      show b - 2 * n - (a - 2 * n) = y.val - x.val by omega]

/-- Simultaneously translating the labels preserves their cyclic distance. -/
theorem circle_distance_shift {n : ℕ} (j x y : Fin (2 * n)) :
    circleDistance (circleShift j x) (circleShift j y) = circleDistance x y := by
  obtain hxy | hyx := le_total x.val y.val
  · exact circle_distance_shift_of_le j x y hxy
  · rw [circle_distance_comm (circleShift j x) (circleShift j y), circle_distance_comm x y]
    exact circle_distance_shift_of_le j y x hyx

/-- The real adversary weight matrix determined by cyclic distances, with zero diagonal. -/
def cyclicWeights (n : ℕ) (γ : ℕ → ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun x y => if x = y then 0 else γ (circleDistance x y)

/-- The source cyclic weight matrix is symmetric. -/
theorem cyclic_weights_symm (n : ℕ) (γ : ℕ → ℝ) (x y : Fin (2 * n)) :
    cyclicWeights n γ x y = cyclicWeights n γ y x := by
  by_cases h : x = y
  · subst y
    rfl
  · simp [cyclicWeights, h, Ne.symm h, circle_distance_comm x y]

/-- The cyclic weight matrix is unchanged by a common translation of its labels. -/
theorem cyclic_weights_shift (n : ℕ) (γ : ℕ → ℝ) (j x y : Fin (2 * n)) :
    cyclicWeights n γ (circleShift j x) (circleShift j y) = cyclicWeights n γ x y := by
  simp only [cyclicWeights, EmbeddingLike.apply_eq_iff_eq, circle_distance_shift]

/-- All entries of the cyclic weight matrix are nonnegative for nonnegative weights. -/
theorem cyclic_weights_nonneg (n : ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i)
    (x y : Fin (2 * n)) : 0 ≤ cyclicWeights n γ x y := by
  unfold cyclicWeights
  split
  · exact le_rfl
  · exact hγ _

/-- The diagonal of a cyclic weight matrix vanishes. -/
theorem cyclic_weights_diagonal (n : ℕ) (γ : ℕ → ℝ) (x : Fin (2 * n)) :
    cyclicWeights n γ x x = 0 := by
  simp [cyclicWeights]

/-- The first half of the origin row has the ordinary forward distances. -/
private theorem cyclic_weights_origin_first (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ) (i : Fin n) :
    cyclicWeights n γ (circleOrigin hn) (firstHalf i) = if i.val = 0 then 0 else γ i.val := by
  have hi := i.isLt
  have heq : circleOrigin hn = firstHalf i ↔ i.val = 0 := by
    rw [← Fin.val_inj]
    exact eq_comm
  have hd : circleDistance (circleOrigin hn) (firstHalf i) = i.val := by
    change min (Nat.dist 0 i.val) (2 * n - Nat.dist 0 i.val) = i.val
    rw [Nat.dist_zero_left, min_eq_left (by omega)]
  simp only [cyclicWeights, heq, hd]

/-- The second half of the origin row has the distances in reverse order. -/
private theorem cyclic_weights_origin_second (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ) (i : Fin n) :
    cyclicWeights n γ (circleOrigin hn) (secondHalf i) = γ (n - i.val) := by
  have hi := i.isLt
  have hne : circleOrigin hn ≠ secondHalf i := by
    intro h
    have hz := congrArg Fin.val h
    change 0 = i.val + n at hz
    omega
  have hd : circleDistance (circleOrigin hn) (secondHalf i) = n - i.val := by
    change min (Nat.dist 0 (i.val + n)) (2 * n - Nat.dist 0 (i.val + n)) = n - i.val
    rw [Nat.dist_zero_left, min_eq_right (by omega)]
    omega
  simp only [cyclicWeights, ite_eq_right hne, hd]

/-- The sum of the origin row is the source primal objective. -/
private theorem cyclic_weights_origin_row_sum (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ) :
    (∑ y, cyclicWeights n γ (circleOrigin hn) y) = objective n γ := by
  let summand (i : ℕ) : ℝ := (if i = 0 then 0 else γ i) + γ (n - i)
  have hsum :
      (∑ y, cyclicWeights n γ (circleOrigin hn) y) = ∑ i ∈ Finset.range n, summand i := by
    rw [← (circleAddressEquiv (n := n)).sum_comp (cyclicWeights n γ (circleOrigin hn)),
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    change cyclicWeights n γ (circleOrigin hn) (secondHalf i) +
      cyclicWeights n γ (circleOrigin hn) (firstHalf i) = summand i.val
    rw [cyclic_weights_origin_first, cyclic_weights_origin_second]
    exact add_comm _ _
  have hsplit :
      (∑ i ∈ Finset.range n, summand i) =
        (∑ i ∈ Finset.range (n - 1), summand (i + 1)) + summand 0 :=
    (congrArg (fun m => ∑ i ∈ Finset.range m, summand i) (show n = n - 1 + 1 by omega)).trans
      (Finset.sum_range_succ' summand (n - 1))
  have hreflect :
      (∑ i ∈ Finset.range (n - 1), γ (n - (i + 1))) =
        ∑ i ∈ Finset.range (n - 1), γ (i + 1) := by
    rw [← Finset.sum_range_reflect (fun i => γ (n - (i + 1))) (n - 1)]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    congr 1
    omega
  rw [hsum, hsplit]
  simp only [summand, Nat.add_one_ne_zero, ite_false, Finset.sum_add_distrib, hreflect,
    ite_true, Nat.sub_zero, zero_add, objective]
  ring

/-- Each row of the cyclic weight matrix sums to the source primal objective. -/
theorem cyclic_weights_row_sum (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ) (x : Fin (2 * n)) :
    (∑ y, cyclicWeights n γ x y) = objective n γ := by
  let j := (circleShift x).symm (circleOrigin hn)
  have hzero : circleShift j x = circleOrigin hn := by
    rw [circle_shift_comm]
    exact (circleShift x).apply_symm_apply (circleOrigin hn)
  calc
    _ = ∑ y, cyclicWeights n γ (circleShift j x) (circleShift j y) :=
      Finset.sum_congr rfl fun y _ => (cyclic_weights_shift n γ j x y).symm
    _ = ∑ y, cyclicWeights n γ (circleOrigin hn) y := by
      rw [hzero]
      exact Equiv.sum_comp (circleShift j) (cyclicWeights n γ (circleOrigin hn))
    _ = _ := cyclic_weights_origin_row_sum n hn γ

/-- Opposite-half distances are `n` minus the ordinary gap within a half. -/
private theorem circle_distance_opposite {n : ℕ} (i j : Fin n) :
    circleDistance (firstHalf i) (secondHalf j) =
      n - Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  have hi := i.isLt
  have hj := j.isLt
  change min (Nat.dist i.val (j.val + n)) (2 * n - Nat.dist i.val (j.val + n)) = _
  rw [Nat.dist_eq_sub_of_le (by omega : i.val ≤ j.val + n)]
  by_cases hij : i.val ≤ j.val
  · rw [Int.natAbs_natCast_sub_natCast_of_le hij, min_eq_right (by omega)]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_ge (by omega : j.val ≤ i.val), min_eq_left (by omega)]
    omega

/-- The cross-block entries of the cyclic weight matrix are those of the source Toeplitz matrix. -/
theorem cyclic_weights_cross (n : ℕ) (γ : ℕ → ℝ) (i j : Fin n) :
    cyclicWeights n γ (firstHalf i) (secondHalf j) = toeplitz n γ i j := by
  have hi := i.isLt
  have hne : firstHalf i ≠ secondHalf j := by
    intro h
    have hval := congrArg Fin.val h
    change i.val = j.val + n at hval
    omega
  simp only [cyclicWeights, ite_eq_right hne, circle_distance_opposite, toeplitz]

/-- The source Toeplitz weights are symmetric for arbitrary `γ`. -/
theorem toeplitz_weights_symm (n : ℕ) (γ : ℕ → ℝ) (i j : Fin n) :
    toeplitz n γ i j = toeplitz n γ j i := by
  unfold toeplitz
  rw [show (i.val : ℤ) - j.val = -((j.val : ℤ) - i.val) by ring, Int.natAbs_neg]

/-- Reading coordinate zero returns one on the first half and zero on the second half. -/
theorem osp_input_zero_halves (n : ℕ) (hn : 0 < n) (p : Fin n × Bool) :
    ospInput n (circleAddressEquiv p) (circleOrigin hn) = if p.2 then 0 else 1 := by
  obtain ⟨i, half⟩ := p
  have hi := i.isLt
  cases half
  · change (if (i.val + 0) % (2 * n) < n then (1 : Fin 2) else 0) = 1
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega : i.val < 2 * n), ite_eq_left hi]
  · change (if (i.val + n + 0) % (2 * n) < n then (1 : Fin 2) else 0) = 0
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega : i.val + n < 2 * n),
      ite_eq_right (by omega : ¬i.val + n < n)]

/-- The reference query mask is one exactly between opposite halves. -/
theorem osp_delta_zero_halves (n : ℕ) (hn : 0 < n) (p q : Fin n × Bool) :
    ospDelta n (circleOrigin hn) (circleAddressEquiv p) (circleAddressEquiv q) =
      if p.2 = q.2 then 0 else 1 := by
  unfold ospDelta sourceAlphabetDelta
  rw [osp_input_zero_halves, osp_input_zero_halves]
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  cases b <;> cases c <;> rfl

/-- Reading an arbitrary coordinate is reading coordinate zero after translation. -/
theorem osp_input_shift (n : ℕ) (hn : 0 < n) (j x : Fin (2 * n)) :
    ospInput n x j = ospInput n (circleShift j x) (circleOrigin hn) := by
  simp only [ospInput, circle_shift_val, circleOrigin, Nat.add_zero, Nat.mod_mod]

/-- The mask at an arbitrary query coordinate is the translated reference mask. -/
theorem osp_delta_shift (n : ℕ) (hn : 0 < n) (j x y : Fin (2 * n)) :
    ospDelta n j x y = ospDelta n (circleOrigin hn) (circleShift j x) (circleShift j y) := by
  unfold ospDelta sourceAlphabetDelta
  rw [osp_input_shift n hn j x, osp_input_shift n hn j y]

/-- In the split address layout, the reference query-masked matrix has zero same-half
blocks and a copy of the source Toeplitz matrix in each opposite-half block. -/
theorem cyclic_weights_mask_zero (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ) (p q : Fin n × Bool) :
    (cyclicWeights n γ (circleAddressEquiv p) (circleAddressEquiv q) : ℂ) *
      ospDelta n (circleOrigin hn) (circleAddressEquiv p) (circleAddressEquiv q) =
        if p.2 = q.2 then 0 else (toeplitz n γ p.1 q.1 : ℂ) := by
  rw [osp_delta_zero_halves]
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  cases b <;> cases c
  · simp
  · change (cyclicWeights n γ (firstHalf i) (secondHalf j) : ℂ) * 1 = _
    simp [cyclic_weights_cross]
  · change (cyclicWeights n γ (secondHalf i) (firstHalf j) : ℂ) * 1 = _
    rw [cyclic_weights_symm n γ (secondHalf i) (firstHalf j), cyclic_weights_cross,
      toeplitz_weights_symm n γ j i]
    simp
  · simp

/-- Every query-masked weight matrix is a cyclic reindexing of the reference blocks. -/
theorem cyclic_weights_mask_shift (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ)
    (j : Fin (2 * n)) (p q : Fin n × Bool) :
    (cyclicWeights n γ ((circleShift j).symm (circleAddressEquiv p))
      ((circleShift j).symm (circleAddressEquiv q)) : ℂ) *
      ospDelta n j ((circleShift j).symm (circleAddressEquiv p))
        ((circleShift j).symm (circleAddressEquiv q)) =
      if p.2 = q.2 then 0 else (toeplitz n γ p.1 q.1 : ℂ) := by
  rw [osp_delta_shift n hn, ← cyclic_weights_shift n γ j,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact cyclic_weights_mask_zero n hn γ p q

end Qatlib.Papers.AdversarySrch07.AdversarySdp
