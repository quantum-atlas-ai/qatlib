/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Fractional rows at the four vertices of the two-bit AND example

[Turturean2026], Example 2.5. The bit `false` encodes a positive input sign.
Integer weights twice the printed rows allow the finite block tests to use exact counting.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound.TwoBit

open Finset

/-- The only accepting input has two positive signs. -/
def accept (x : Cube Bool) : Bool := !(x false || x true)

/-- At a zero-input put the entire cost on its sole negative bit, or split it between both. -/
def twiceWeight (x : Cube Bool) (i : Bool) : ℕ :=
  if accept x then 2 else if x false && x true then 1 else if x i then 2 else 0

/-- Every sensitive block has weight at least two in the doubled integer convention. -/
private theorem block_weight : ∀ (x : Cube Bool) (S : Finset Bool),
    accept (flipSet x S) ≠ accept x → 2 ≤ ∑ i ∈ S, twiceWeight x i := by decide

/-- The fractional rows in the example satisfy every sensitive-block inequality. -/
theorem displayed_rows (x : Cube Bool) : IsRow accept x (fun i => (twiceWeight x i : ℝ) / 2) := by
  refine ⟨fun i => by positivity, fun S hs => ?_⟩
  rw [← Finset.sum_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
  exact_mod_cast block_weight x S hs

/-- The exhibited rows attain cost two on the accepting vertex and one on every rejecting vertex. -/
theorem displayed_cost (x : Cube Bool) :
    (∑ i, (twiceWeight x i : ℝ) / 2) = if accept x then 2 else 1 := by
  have h : ∀ y : Cube Bool, (∑ i, twiceWeight y i) = if accept y then 4 else 2 := by decide
  rw [← Finset.sum_div, ← Nat.cast_sum, h]
  split <;> norm_num

/-- Any real row at the accepting vertex must spend at least one on each coordinate. -/
theorem accepting_row_lower {x : Cube Bool} (hx : accept x = true) {a : Bool → ℝ}
    (ha : IsRow accept x a) : 2 ≤ ∑ i, a i := by
  have sensitive : ∀ (y : Cube Bool), accept y = true → ∀ i : Bool,
      accept (flipSet y {i}) ≠ accept y := by decide
  have hi (i : Bool) : 1 ≤ a i := by
    simpa using ha.2 {i} (sensitive x hx i)
  rw [Fintype.sum_bool]
  linarith [hi true, hi false]

/-- Any row on a rejecting vertex has cost at least one, because the all-positive vertex
has the opposite output. -/
theorem rejecting_row_lower {x : Cube Bool} (hx : accept x = false) {a : Bool → ℝ}
    (ha : IsRow accept x a) : 1 ≤ ∑ i, a i := by
  exact Bridge.row_norm_ge_one (y := fun _ => false) (by rw [hx]; decide) ha

/-- Each direction has one outgoing boundary edge and flip probability one half. -/
theorem boundary_and_influence (i : Bool) : bdry accept i = 1 ∧ infl accept i = 1 / 2 := by
  have hb : ∀ j : Bool, bdry accept j = 1 := by decide
  have hc : ∀ j : Bool, (univ.filter fun x : Cube Bool =>
    accept (flipSet x {j}) ≠ accept x).card = 2 := by decide
  exact ⟨hb i, by norm_num [infl, hc]⟩

/-- At the sole accepting vertex, precisely the nonempty sets are sensitive,
and the only wing is the empty coordinate set. -/
theorem sensitive_and_wing_at_acceptance :
    ∀ (x : Cube Bool), accept x = true → ∀ S : Finset Bool,
      (accept (flipSet x S) ≠ accept x ↔ S.Nonempty) ∧ (IsWing accept x S ↔ S = ∅) := by
  unfold IsWing
  decide

/-- The normalized two-sided expression for the displayed rows is exactly three eighths. -/
theorem reciprocal_product :
    4 * ((∑ x : Cube Bool, if accept x then 1 / (∑ i, (twiceWeight x i : ℝ) / 2) else 0) / 4) *
      ((∑ x : Cube Bool, if accept x then 0 else 1 / (∑ i, (twiceWeight x i : ℝ) / 2)) / 4) =
      3 / 8 := by
  classical
  have hp : (univ.filter fun x : Cube Bool => accept x = true).card = 1 := by decide
  have hn : (univ.filter fun x : Cube Bool => ¬ accept x = true).card = 3 := by decide
  simp only [displayed_cost]
  have pone (x : Cube Bool) : (if accept x then (1 : ℝ) / (if accept x then 2 else 1) else 0) =
      if accept x then 1 / 2 else 0 := by cases e : accept x <;> simp
  have pzero (x : Cube Bool) : (if accept x then (0 : ℝ) else 1 / (if accept x then 2 else 1)) =
      if ¬ accept x = true then 1 else 0 := by cases e : accept x <;> simp
  simp only [pone, pzero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hp, hn]
  norm_num

end Qatlib.Papers.Influence26.InfluenceBound.TwoBit
