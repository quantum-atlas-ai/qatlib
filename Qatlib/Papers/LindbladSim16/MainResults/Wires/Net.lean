/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Transform

@[expose] public section

/-!
# Sharing intermediate binary tests without duplicating their cost
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Wires

variable {I J K : Type} {a b c g h k n s t : ℕ}

/-- A collection of Boolean functions of the classical record. -/
abbrev Signals (I : Type) := Set (I → Bool)

/-- Derive a set of control bits using at most the given number of
two-input Boolean operations, with fanout to later operations.
The physical embedding uses a separate clean target for each operation. -/
inductive Net : Signals I → Signals I → ℕ → Prop
  | subset {A B} (h : B ⊆ A) : Net A B 0
  | cell {A} {p q : I → Bool} (hp : p ∈ A) (hq : q ∈ A) (f : Bool → Bool → Bool) :
      Net A {fun x => f (p x) (q x)} 1
  | trans {A B C} {s t} (h : Net A B s) (k : Net B C t) : Net A C (s+t)
  | frame {A B} {s} (h : Net A B s) (D : Signals I) : Net (A ∪ D) (B ∪ D) s
  | increase {A B} {s t} (h : Net A B s) (ht : s ≤ t) : Net A B t

namespace Net

variable {A B C D : Signals I}

theorem left (h : Net A B s) (hd : A ⊆ D) : Net D B s := by
  simpa only [zero_add] using (subset hd).trans h

theorem right (h : Net A B s) (hd : D ⊆ B) : Net A D s := by
  simpa only [add_zero] using h.trans (subset hd)

theorem keep (h : Net A B s) : Net A (A ∪ B) s :=
  ((h.frame A).left (Set.union_subset (Set.Subset.rfl) (Set.Subset.rfl))).right
    (Set.union_comm A B).le

theorem chain (h : Net A B s) (k : Net (A ∪ B) C t) : Net A C (s+t) :=
  h.keep.trans k

theorem both (h : Net A B s) (k : Net A C t) : Net A (B ∪ C) (s+t) := by
  have hh : Net (A ∪ B) (C ∪ B) t := k.frame B
  exact (h.chain hh).right (Set.union_comm B C).le

theorem congr (h : Net A B s) (he : B = D) : Net A D s := he ▸ h

/-- Independent derivations may use the same source wires. -/
theorem all [Fintype J] (f : J → Signals I) (h : ∀ j, Net A (f j) s) :
    Net A (⋃ j, f j) (Fintype.card J*s) := by
  classical
  suffices hh : ∀ t : Finset J, Net A (⋃ j ∈ t, f j) (t.card*s) by
    simpa using hh Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp; exact subset (Set.empty_subset _)
  | @insert j t hj ih =>
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul,add_comm]
    have he : (⋃ i ∈ insert j t, f i) = f j ∪ ⋃ i ∈ t, f i := by
      ext p
      simp
    rw [he]
    exact (h j).both ih

end Net

end Qatlib.Papers.LindbladSim16.MainResults.Wires
