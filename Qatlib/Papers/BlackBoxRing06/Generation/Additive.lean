/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

@[expose] public section

/-!
# Additive generation of black-box rings

[ArvindDasMukhopadhyay2006], Lemma 2, p. 128, detects additive generation
by testing closure under right multiplication by the input generators.
Rings need no multiplicative identity. The residue-fibre example concerns
the sampling probability in Lemma 1, before pushforward to the ring.

* [Arvind, Das and Mukhopadhyay, 2006](https://doi.org/10.1007/11809678_15)
-/

namespace Qatlib.Papers.BlackBoxRing06

variable {R : Type*} [NonUnitalRing R]

/-- Stability under the right generator actions implies stability under their additive span. -/
theorem mul_mem_additive_closure {S : Set R} (x : R) (hx : x ∈ AddSubgroup.closure S)
    (h : ∀ a ∈ AddSubgroup.closure S, ∀ r ∈ S, a * r ∈ AddSubgroup.closure S)
    {y : R} (hy : y ∈ AddSubgroup.closure S) : x * y ∈ AddSubgroup.closure S := by
  induction hy using AddSubgroup.closure_induction with
  | mem r hr => exact h x hx r hr
  | zero => simpa only [mul_zero] using (AddSubgroup.closure S).zero_mem
  | add a b _ _ ih₁ ih₂ =>
    simpa only [mul_add] using (AddSubgroup.closure S).add_mem ih₁ ih₂
  | neg a _ ih => simpa only [mul_neg] using (AddSubgroup.closure S).neg_mem ih

/-- Additive and ring generation agree exactly when the right generator actions preserve the span. -/
theorem closure_eq_iff {S : Set R} :
    AddSubgroup.closure S = (NonUnitalSubring.closure S).toAddSubgroup ↔
      ∀ a ∈ AddSubgroup.closure S, ∀ r ∈ S, a * r ∈ AddSubgroup.closure S := by
  constructor
  · intro heq a ha r hr
    rw [heq] at ha ⊢
    exact (NonUnitalSubring.closure S).mul_mem ha (NonUnitalSubring.subset_closure hr)
  · intro h
    let T : NonUnitalSubring R :=
      { AddSubgroup.closure S with
        mul_mem' := fun hx hy => mul_mem_additive_closure _ hx h hy }
    apply le_antisymm
    · exact (AddSubgroup.closure_le _).2 NonUnitalSubring.subset_closure
    · exact NonUnitalSubring.closure_le.mpr (show S ⊆ T from AddSubgroup.subset_closure)

/-- The number of odd integers in a one-based sample interval. -/
def oddResidueCount (M : ℕ) : ℕ :=
  ((Finset.range M).filter (fun x => (x + 1) % 2 = 1)).card

/-- In an odd-length interval the odd residue occurs once more than the even residue. -/
theorem odd_residue_count (t : ℕ) : oddResidueCount (2 * t + 1) = t + 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have heq : 2 * (t + 1) + 1 = (2 * t + 1 + 1) + 1 := by omega
    rw [heq]
    unfold oddResidueCount at *
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left (by omega),
      Finset.card_insert_of_notMem (by simp), Finset.range_add_one, Finset.filter_insert,
      ite_eq_right (by omega), ih]

/-- Thus the odd residue can have mass strictly above one half, at arbitrarily large sample sizes. -/
theorem odd_residue_exceeds_uniform (t : ℕ) :
    2 * oddResidueCount (2 * t + 1) > 2 * t + 1 := by
  rw [odd_residue_count]
  omega

end Qatlib.Papers.BlackBoxRing06
