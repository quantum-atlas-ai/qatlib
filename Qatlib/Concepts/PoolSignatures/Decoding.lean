/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Reconstructing neighborhoods from pooled signatures

For two independent shores of a hidden graph, the selected vertices in the
left and right shores can contribute only cross edges. With one recovered
left hit set per sample of the right shore, support containment accepts any
true neighbor. A sample containing the candidate and avoiding the true
neighborhood rejects a false candidate. This is the decoding rule in
[FerberHardiman24], Lemma 2.6.
-/

namespace Qatlib.Concepts.PoolSignatures.Decoding

variable {A B I : Type*}

/-- The induced-subset OR response on two independent shores, given their cross neighborhoods. -/
def pooledResponse (neighbors : A → Finset B) (S : Finset A) (T : Finset B) : Prop :=
  ∃ a ∈ S, ∃ b ∈ T, b ∈ neighbors a

/-- A correct pooled left hit set records exactly the rows touched by the sample. -/
def ExactHits (neighbors : A → Finset B) (samples : I → Finset B) (hits : I → Finset A) : Prop :=
  ∀ i a, a ∈ hits i ↔ ∃ b ∈ samples i, b ∈ neighbors a

/-- One pair of selected shores is one pooled OR query to the hit vector. -/
theorem pooled_eq_hit_test (neighbors : A → Finset B) (samples : I → Finset B)
    (hits : I → Finset A) (h : ExactHits neighbors samples hits) (i : I) (S : Finset A) :
    pooledResponse neighbors S (samples i) ↔ ∃ a ∈ S, a ∈ hits i := by
  simp only [pooledResponse, h i]

/-- The candidate column's support is contained in the row's observed support. -/
def Accepts (samples : I → Finset B) (hits : I → Finset A) (a : A) (b : B) : Prop :=
  ∀ i, b ∈ samples i → a ∈ hits i

/-- Every nonneighbor has a sample including it and avoiding all the true neighbors. -/
def Separates (neighbors : A → Finset B) (samples : I → Finset B) : Prop :=
  ∀ a b, b ∉ neighbors a → ∃ i, b ∈ samples i ∧ ∀ x ∈ samples i, x ∉ neighbors a

/-- The containment test has no false negatives, and separating samples remove all false positives. -/
theorem accepts_iff_neighbor (neighbors : A → Finset B) (samples : I → Finset B)
    (hits : I → Finset A) (hexact : ExactHits neighbors samples hits)
    (hsep : Separates neighbors samples) (a : A) (b : B) :
    Accepts samples hits a b ↔ b ∈ neighbors a := by
  constructor
  · intro haccept
    by_contra hno
    obtain ⟨i, hi, hx⟩ := hsep a b hno
    obtain ⟨x, hxi, hxa⟩ := (hexact i a).mp (haccept i hi)
    exact hx x hxi hxa
  · intro hb i hi
    exact (hexact i a).mpr ⟨b, hi, hb⟩

/-- Apply the support test to every possible right vertex of a given row. -/
def recover [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]
    (samples : I → Finset B) (hits : I → Finset A) (a : A) : Finset B :=
  Finset.univ.filter fun b => ∀ i, b ∈ samples i → a ∈ hits i

/-- Exact pooled hit readouts and separating samples reconstruct each full neighborhood. -/
theorem recover_eq [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]
    (neighbors : A → Finset B) (samples : I → Finset B) (hits : I → Finset A)
    (hexact : ExactHits neighbors samples hits) (hsep : Separates neighbors samples) (a : A) :
    recover samples hits a = neighbors a := by
  ext b
  simpa only [recover, Finset.mem_filter, Finset.mem_univ, true_and, Accepts] using
    accepts_iff_neighbor neighbors samples hits hexact hsep a b

end Qatlib.Concepts.PoolSignatures.Decoding
