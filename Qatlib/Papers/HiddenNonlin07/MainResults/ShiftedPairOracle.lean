/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # A two-query shifted subset problem

In Appendix A of [Childs et al.][ChildsSchulmanVazirani2007], the forward
oracle for a shifted subset can be queried at two encrypted point labels and
one fixed encrypted shift label. For a two-point set, the squared difference
of the two outputs is invariant under translation and under either hidden
ordering of the labels. This gives an exact classical test for one bit of
the hidden set in a promise family with identical input sizes.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.HiddenNonlin07.MainResults

/-- The forward point oracle for the shifted set `{0, a}` with encrypted binary labels. -/
def shiftedPairOracle {q : ℕ} (a shift : ZMod q) (label : Bool ≃ Bool) (b : Bool) : ZMod q :=
  shift + if label b then a else 0

/-- Either hidden ordering of the two labels gives the same squared output difference. -/
theorem shifted_pair_output_difference {q : ℕ} (a shift : ZMod q) (label : Bool ≃ Bool) :
    (shiftedPairOracle a shift label true - shiftedPairOracle a shift label false) ^ 2 = a ^ 2 := by
  have hne : label false ≠ label true := label.injective.ne (by decide)
  cases hf : label false <;> cases ht : label true
  · simp [hf, ht] at hne
  · simp [shiftedPairOracle, hf, ht]
  · simp [shiftedPairOracle, hf, ht]
  · simp [hf, ht] at hne

/-- The two forward queries use the same encrypted shift label, which is the only one. -/
def shiftedPairQueries : List Bool := [false, true]

/-- Read the squared difference from the two ordered oracle answers. -/
def shiftedPairDecision {q : ℕ} (oracle : Bool → ZMod q) : Bool × ℕ :=
  let replies := shiftedPairQueries.map oracle
  let bit := match replies with
    | [left, right] => decide ((right - left) ^ 2 = 1)
    | _ => false
  (bit, shiftedPairQueries.length)

/-- Two forward oracle calls distinguish `{0, 1}` from `{0, 2}` for every shift and
relabeling, when the field is the residue field of a prime greater than four. The same
identity holds for any residue modulus greater than four. -/
theorem two_queries_distinguish_shifted_pairs {q : ℕ} (hq : 4 < q)
    (s₁ s₂ : ZMod q) (l₁ l₂ : Bool ≃ Bool) :
    shiftedPairDecision (shiftedPairOracle 1 s₁ l₁) = (true, 2) ∧
      shiftedPairDecision (shiftedPairOracle 2 s₂ l₂) = (false, 2) := by
  have hne : (2 : ZMod q) ^ 2 ≠ 1 := by
    have hsquare : (2 : ZMod q) ^ 2 = 4 := by ring
    rw [hsquare]
    intro h
    have hv := congrArg ZMod.val h
    have hfour : (4 : ZMod q).val = 4 := by
      rw [ZMod.val_ofNat, Nat.mod_eq_of_lt hq]
    have hone : (1 : ZMod q).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt (by omega : 1 < q))
    rw [hfour, hone] at hv
    omega
  constructor
  · simp [shiftedPairDecision, shiftedPairQueries, shifted_pair_output_difference]
  · simp [shiftedPairDecision, shiftedPairQueries, shifted_pair_output_difference, hne]

end Qatlib.Papers.HiddenNonlin07.MainResults
