/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.Positivity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The first-coordinate examples for the weighted inequalities

[Turturean2026], Examples 4.4, 5.5 and 7.5. The dimension is `m+1`, including the
one-dimensional case. The bit `false` encodes a positive input sign.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound.DictatorRows

open Finset
variable {m : ℕ}

/-- The first coordinate has positive sign. -/
def accept (x : Cube (Fin (m + 1))) : Bool := !(x 0)

/-- The row field with first component `c` and every other component zero. -/
def row (c : ℝ) (_x : Cube (Fin (m + 1))) (j : Fin (m + 1)) : ℝ :=
  if j = 0 then c else 0

/-- The half cube on which the Boolean dictator returns `b`. -/
def side (m : ℕ) (b : Bool) : Finset (Cube (Fin (m + 1))) :=
  univ.filter fun x => accept x = b

/-- A sign condition fixes the input bit to its complement. -/
private theorem accept_eq_iff (x : Cube (Fin (m + 1))) (b : Bool) :
    accept x = b ↔ x 0 = !b := by
  cases h : x 0 <;> cases b <;> simp [accept, h]

/-- Deleting the first coordinate bijects either half of the cube with the entire smaller cube. -/
theorem card_side (m : ℕ) (b : Bool) : (side m b).card = 2 ^ m := by
  classical
  calc
    (side m b).card = (univ : Finset (Cube (Fin m))).card := by
      apply Finset.card_bij (fun x _ => Fin.tail x)
      · intro x _
        exact mem_univ _
      · intro x hx y hy ht
        have h0 : x 0 = y 0 := ((accept_eq_iff x b).mp (mem_filter.mp hx).2).trans
          ((accept_eq_iff y b).mp (mem_filter.mp hy).2).symm
        calc
          x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
          _ = Fin.cons (y 0) (Fin.tail y) := by rw [h0, ht]
          _ = y := Fin.cons_self_tail y
      · intro y _
        refine ⟨Fin.cons (!b) y, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.tail_cons _ _⟩
        exact (accept_eq_iff _ b).mpr (Fin.cons_zero _ _)
    _ = 2 ^ m := by simp [Cube]

/-- A block is sensitive exactly when it contains the first coordinate. -/
theorem sensitive_iff (x : Cube (Fin (m + 1))) (S : Finset (Fin (m + 1))) :
    accept (flipSet x S) ≠ accept x ↔ 0 ∈ S := by
  by_cases h : 0 ∈ S <;> cases h0 : x 0 <;> simp [accept, flipSet, h, h0]

/-- The unit row is a fractional certificate at every point. -/
theorem boolean_row (x : Cube (Fin (m + 1))) : IsRow accept x (row 1 x) := by
  refine ⟨fun j => by by_cases h : j = 0 <;> simp [row, h], fun S h => ?_⟩
  simp [row, (sensitive_iff x S).mp h]

/-- The cost of the displayed Boolean row is one at every vertex. -/
theorem boolean_row_cost (x : Cube (Fin (m + 1))) : (∑ j, row 1 x j) = 1 := by
  simp [row]

/-- The antipodal zone of the dictator is its whole accepting half. -/
theorem zone_eq_side (m : ℕ) : zone (@accept m) = side m true := by
  ext x
  cases h : x 0 <;> simp [zone, side, accept, antipode, h]

/-- Only the first direction crosses the boundary, once at each accepting point. -/
theorem boundary (j : Fin (m + 1)) :
    bdry accept j = if j = 0 then 2 ^ m else 0 := by
  classical
  by_cases h : j = 0
  · subst j
    have he : (univ.filter fun x : Cube (Fin (m + 1)) =>
        accept x = true ∧ accept (flipSet x {0}) = false) = side m true := by
      ext x
      cases hx : x 0 <;> simp [side, accept, flipSet, hx]
    simp [bdry, he, card_side]
  · have he : (univ.filter fun x : Cube (Fin (m + 1)) =>
        accept x = true ∧ accept (flipSet x {j}) = false) = ∅ := by
      ext x
      cases hx : x 0 <;> simp [accept, flipSet, Ne.symm h]
    simp [bdry, he, h]

/-- The first direction has Boolean influence one and every other direction has influence zero. -/
theorem influence (j : Fin (m + 1)) : infl accept j = if j = 0 then 1 else 0 := by
  unfold infl
  simp only [sensitive_iff, mem_singleton]
  by_cases hj : j = 0
  · subst j
    simp [Cube]
  · simp [hj, Ne.symm hj]

/-- The weighted row overlap on any set is supported at its first coordinate. -/
theorem overlap_value (w : Fin (m + 1) → ℝ) (c : ℝ)
    (x y : Cube (Fin (m + 1))) (S : Finset (Fin (m + 1))) :
    ∑ j ∈ S, w j * row c x j * row c y j = if 0 ∈ S then w 0 * c * c else 0 := by
  classical
  calc
    _ = ∑ j ∈ S, if j = 0 then w j * c * c else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j = 0 <;> simp [row, hj]
    _ = _ := by simp

/-- The boundary side of the weighted antipodal inequality. -/
theorem weighted_boundary (w : Fin (m + 1) → ℝ) :
    (∑ j, (bdry accept j : ℝ) / w j) = 2 ^ m / w 0 := by
  classical
  rw [Finset.sum_eq_single 0]
  · simp [boundary]
  · intro j _ hj
    simp [boundary, hj]
  · simp

/-- Example 4.4: both complete expressions equal the half-cube cardinality divided by `w₁`. -/
theorem antipodal_equality (w : Fin (m + 1) → ℝ) :
    (∑ u ∈ zone (@accept m), (∑ j, w j * row 1 u j * row 1 (antipode u) j)⁻¹) =
        2 ^ m / w 0 ∧
    (∑ j, (bdry accept j : ℝ) / w j) = 2 ^ m / w 0 := by
  refine ⟨?_, weighted_boundary w⟩
  simp [overlap_value, zone_eq_side, card_side, nsmul_eq_mul, div_eq_mul_inv]

/-- Opposite Boolean outputs force the first coordinate into the difference set. -/
private theorem first_mem {x y : Cube (Fin (m + 1))} (hx : accept x = true)
    (hy : accept y = false) : 0 ∈ diffSet x y := by
  have h0 := (accept_eq_iff x true).mp hx
  have h1 := (accept_eq_iff y false).mp hy
  simp [diffSet, h0, h1]

/-- Two independent sign conditions leave four to the power `m` ordered pairs. -/
private theorem four_pow (m : ℕ) : (2 : ℝ) ^ m * 2 ^ m = 4 ^ m := by
  rw [← mul_pow]; norm_num

/-- Summing a function that has one common value on the positive-negative pairs counts them. -/
private theorem sum_cross (F : Cube (Fin (m + 1)) → Cube (Fin (m + 1)) → ℝ) (c : ℝ)
    (h : ∀ x ∈ side m true, ∀ y ∈ side m false, F x y = c) :
    ∑ x ∈ side m true, ∑ y ∈ side m false, F x y = 4 ^ m * c := by
  calc
    _ = ∑ x ∈ side m true, ∑ _y ∈ side m false, c :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => h x hx y hy
    _ = _ := by simp [card_side, nsmul_eq_mul, ← mul_assoc, four_pow]

/-- The reciprocal row cost is one; its uniform expectation restricted to either sign is one half. -/
theorem reciprocal_expectation (m : ℕ) (b : Bool) :
    (∑ x ∈ side m b, (∑ j, row 1 x j)⁻¹) / 2 ^ (m + 1) = 1 / 2 := by
  simp [row, card_side, nsmul_eq_mul, pow_succ]
  field_simp

/-- Example 5.5: the two-sided product exactly equals the influence in the first direction. -/
theorem two_sided_equality (m : ℕ) :
    4 * ((∑ x ∈ side m true, (∑ j, row 1 x j)⁻¹) / 2 ^ (m + 1)) *
      ((∑ x ∈ side m false, (∑ j, row 1 x j)⁻¹) / 2 ^ (m + 1)) =
      infl (@accept m) 0 := by
  norm_num [reciprocal_expectation, influence]

/-- Example 5.5: the weighted all-pairs sum and its boundary bound both equal `4^m / w₁`. -/
theorem all_pairs_equality (w : Fin (m + 1) → ℝ) :
    (∑ x ∈ side m true, ∑ y ∈ side m false,
      (∑ j ∈ diffSet x y, w j * row 1 x j * row 1 y j)⁻¹) = 4 ^ m / w 0 ∧
      2 ^ m * (∑ j, (bdry accept j : ℝ) / w j) = 4 ^ m / w 0 := by
  constructor
  · rw [div_eq_mul_inv]
    apply sum_cross
    intro x hx y hy
    simp [overlap_value, first_mem (mem_filter.mp hx).2 (mem_filter.mp hy).2]
  · rw [weighted_boundary, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, four_pow]

/-- The exact magnitude of the sign dictator's change under a simultaneous block flip. -/
theorem signed_block_change (x : Cube (Fin (m + 1))) (S : Finset (Fin (m + 1))) :
    |Bridge.dict 0 x - Bridge.dict 0 (flipSet x S)| = if 0 ∈ S then 2 else 0 := by
  by_cases h : 0 ∈ S <;> cases h0 : x 0 <;> norm_num [Bridge.dict, flipSet, h, h0]

/-- Twice the Boolean row is a real row; in fact it reproduces every absolute difference exactly. -/
theorem signed_row (x : Cube (Fin (m + 1))) :
    (∀ j, 0 ≤ row 2 x j) ∧
      ∀ y : Cube (Fin (m + 1)), |Bridge.dict 0 x - Bridge.dict 0 y| =
        ∑ j ∈ diffSet x y, row 2 x j := by
  refine ⟨fun j => by by_cases h : j = 0 <;> simp [row, h], fun y => ?_⟩
  simpa [Bridge.flipSet_diffSet, row] using signed_block_change x (diffSet x y)

/-- A strict decrease of the real dictator is equivalent to an ordered pair of opposite signs. -/
theorem strict_iff (x y : Cube (Fin (m + 1))) :
    Bridge.dict 0 y < Bridge.dict 0 x ↔ accept x = true ∧ accept y = false := by
  cases hx : x 0 <;> cases hy : y 0 <;> norm_num [Bridge.dict, accept, hx, hy]

/-- There are exactly `4^m` ordered strict decreases of the signed dictator. -/
theorem cardinal_descents (m : ℕ) :
    (univ.filter fun q : Cube (Fin (m + 1)) × Cube (Fin (m + 1)) =>
      Bridge.dict 0 q.2 < Bridge.dict 0 q.1).card = 4 ^ m := by
  classical
  have he : (univ.filter fun q : Cube (Fin (m + 1)) × Cube (Fin (m + 1)) =>
      Bridge.dict 0 q.2 < Bridge.dict 0 q.1) = (side m true) ×ˢ (side m false) := by
    ext q
    simp [side, strict_iff]
  rw [he, card_product, card_side, card_side, ← mul_pow]; norm_num

/-- On every strict pair the cubic numerator is eight and the overlap is four times `w₁`. -/
theorem signed_pair (w : Fin (m + 1) → ℝ) {x y : Cube (Fin (m + 1))}
    (h : Bridge.dict 0 y < Bridge.dict 0 x) :
    (Bridge.dict 0 x - Bridge.dict 0 y) ^ 3 = 8 ∧
    (∑ j ∈ diffSet x y, w j * row 2 x j * row 2 y j) = 4 * w 0 := by
  obtain ⟨hx, hy⟩ := (strict_iff x y).mp h
  have h0 := (accept_eq_iff x true).mp hx
  have h1 := (accept_eq_iff y false).mp hy
  constructor
  · norm_num [Bridge.dict, h0, h1]
  · rw [overlap_value, ite_eq_left (first_mem hx hy)]
    ring

/-- The signed function has mean absolute increment two in its first direction and zero elsewhere. -/
theorem signed_increment (j : Fin (m + 1)) :
    meanAbsIncr (Bridge.dict 0) j = if j = 0 then 2 else 0 := by
  have hcard : (Fintype.card (Cube (Fin (m + 1))) : ℝ) = 2 ^ (m + 1) := by
    simp
  by_cases h : j = 0
  · subst j
    simp [meanAbsIncr, signed_block_change, nsmul_eq_mul, Fintype.card_fin]
  · simp [meanAbsIncr, signed_block_change, Ne.symm h, h]

/-- Rewrite a sum over all strict descents using the accepting and rejecting half cubes. -/
private theorem sum_descents (F : Cube (Fin (m + 1)) → Cube (Fin (m + 1)) → ℝ) :
    (∑ x, ∑ y ∈ univ.filter (fun y => Bridge.dict 0 y < Bridge.dict 0 x), F x y) =
    ∑ x ∈ side m true, ∑ y ∈ side m false, F x y := by
  classical
  unfold side
  conv_rhs => rw [Finset.sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : accept x = true <;> simp [strict_iff, hx]

/-- Example 7.5: the exact two sides of the integrated inequality, evaluated on the signed dictator. -/
theorem integrated_values (w : Fin (m + 1) → ℝ) (hw : ∀ j, 0 < w j) :
    (∑ x, ∑ y ∈ univ.filter (fun y => Bridge.dict 0 y < Bridge.dict 0 x),
      (Bridge.dict 0 x - Bridge.dict 0 y) ^ 3 /
        (6 * ∑ j ∈ diffSet x y, w j * row 2 x j * row 2 y j)) = 4 ^ m / (3 * w 0) ∧
    4 ^ m * (∑ j, meanAbsIncr (Bridge.dict 0) j / w j) = 2 * 4 ^ m / w 0 := by
  classical
  constructor
  · rw [sum_descents]
    conv_rhs => rw [div_eq_mul_inv]
    apply sum_cross
    intro x hx y hy
    obtain ⟨hnum, hden⟩ := signed_pair w ((strict_iff x y).mpr
      ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2⟩)
    rw [hnum, hden]
    field_simp [(hw 0).ne']
    ring
  · rw [Finset.sum_eq_single 0]
    · simp [signed_increment]
      ring
    · intro j _ hj
      simp [signed_increment, hj]
    · simp

end Qatlib.Papers.Influence26.InfluenceBound.DictatorRows
