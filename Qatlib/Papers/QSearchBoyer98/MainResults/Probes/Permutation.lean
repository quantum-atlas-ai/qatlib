/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Probes.Average
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Search in a uniformly permuted order has equal mean on every target set
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Probes

open scoped Classical
open Finset

variable {N P Q k t : ℕ}


variable [NeZero N]

/-- Visit every row once in the chosen order. Only the first N terms
are used. -/
def order (σ : Equiv.Perm (Fin N)) (i : ℕ) := σ (Fin.ofNat N i)

theorem exact_width (σ : Equiv.Perm (Fin N)) (k : ℕ) (h : k ≤ N) :
    (seen (order σ) k).card = k := by
  unfold seen
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  have hi' := lt_of_lt_of_le (mem_range.mp hi) h
  have hj' := lt_of_lt_of_le (mem_range.mp hj) h
  have ht := congrArg Fin.val (σ.injective he)
  simpa [Fin.ofNat,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] using ht

/-- An order without repetitions always verifies by the sharp worst
case threshold. -/
theorem verified (σ : Equiv.Perm (Fin N)) (A : Finset (Fin N)) (ha : 0 < A.card) :
    probes (order σ) A ≤ N-A.card+1 := by
  apply upper
  intro h
  have hh := card_le_univ (A ∪ seen (order σ) (N-A.card+1))
  rw [card_union_of_disjoint h,Fintype.card_fin,exact_width _ _ (by omega)] at hh
  omega

omit [NeZero N] in
private theorem relabel (A B : Finset (Fin N)) (h : A.card = B.card) :
    ∃ τ : Equiv.Perm (Fin N), ∀ i, i ∈ A ↔ τ i ∈ B := by
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : A => i.val) (fun i : A => (e i).val)
    Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨τ,fun i => ⟨fun hi => ?_,fun hi => ?_⟩⟩
  · change τ (⟨i,hi⟩:A).val ∈ B
    rw [hτ]
    exact (e _).property
  · obtain ⟨a,ha⟩ := e.surjective ⟨τ i,hi⟩
    have he : τ a.val = τ i := by rw [hτ,ha]
    rw [← τ.injective he]
    exact a.property

/-- Randomizing the order removes the dependence on which addresses
are marked. This sum is over all permutations, with no assumption of
random placement of targets. -/
theorem symmetric (A B : Finset (Fin N)) (h : A.card = B.card) :
    ∑ σ : Equiv.Perm (Fin N), probes (order σ) A =
      ∑ σ : Equiv.Perm (Fin N), probes (order σ) B := by
  obtain ⟨τ,hτ⟩ := relabel A B h
  let e : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) :=
    ⟨fun σ => σ.trans τ,fun σ => σ.trans τ.symm,
      fun σ => by ext; simp,fun σ => by ext; simp⟩
  apply Fintype.sum_equiv e
  intro σ
  apply sum_congr rfl
  intro i _
  have he : Disjoint A (seen (order σ) i) ↔ Disjoint B (seen (order (e σ)) i) := by
    rw [disjoint_right,disjoint_right]
    constructor
    · intro hd j hj
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
      exact fun hj => hd (mem_image_of_mem (order σ) hs) ((hτ _).mpr hj)
    · intro hd j hj
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
      exact fun hj => hd (mem_image_of_mem (order (e σ)) hs) ((hτ _).mp hj)
  simp only [he]

end Qatlib.Papers.QSearchBoyer98.MainResults.Probes
