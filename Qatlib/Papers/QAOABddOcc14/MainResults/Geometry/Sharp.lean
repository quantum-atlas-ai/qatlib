/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Degree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Exact sign counts for regular linear triple systems
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Incidence

variable {n : ℕ}

variable {T : Finset (Triple n)} {p : Triple n} {D : ℕ}

/-- Distinct equations share at most one site. -/
def linear (T : Finset (Triple n)) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, q ≠ p → ∀ i ∈ p.sites, i ∈ q.sites →
    ∀ j ∈ p.sites, j ∈ q.sites → i = j

/-- Each occupied site appears in exactly D+1 equations. -/
def regular (T : Finset (Triple n)) (D : ℕ) : Prop :=
  ∀ p ∈ T, ∀ i ∈ p.sites, (through T i).card = D+1

/-- Regularity on occupied sites suffices for the source degree constraint. -/
theorem regular.bounded (h : regular T D) : bounded T D := by
  intro i
  by_cases he : (through T i).Nonempty
  · obtain ⟨p,hp⟩ := he
    have h' := Finset.mem_filter.mp hp
    exact (h p h'.1 i h'.2).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]; omega

/-- Every other equation at a marked site survives the triple flip. -/
theorem linear.near_eq (h : linear T) (hp : p ∈ T) :
    near T p = p.sites.biUnion (fun i => (through T i).erase p) := by
  refine Finset.Subset.antisymm (near_subset T p) ?_
  intro q hq
  obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hm
  have h' := Finset.mem_filter.mp hq
  apply (mem_near T p q).mpr
  refine ⟨h'.1,Finset.card_eq_one_iff_existsUnique.mpr ⟨i,Finset.mem_inter.mpr ⟨h'.2,hi⟩,?_⟩⟩
  intro j hj
  obtain ⟨hj',hj''⟩ := Finset.mem_inter.mp hj
  exact h p hp q h'.1 hne j hj'' hj' i hi h'.2

/-- In a regular linear triple system the upper bound on the number of
active neighbours is attained by every present equation. -/
theorem exact_degree (h : linear T) (hr : regular T D) (hp : p ∈ T) :
    (near T p).card = 3*D := by
  have hd : (p.sites : Set (Fin n)).PairwiseDisjoint (fun i => (through T i).erase p) := by
    intro i hi j hj hne
    refine Finset.disjoint_left.mpr ?_
    intro q hq₁ hq₂
    obtain ⟨hne',hq⟩ := Finset.mem_erase.mp hq₁
    have hq' := Finset.mem_filter.mp hq
    have hj' := (Finset.mem_filter.mp (Finset.mem_erase.mp hq₂).2).2
    exact hne (h p hp q hq'.1 hne' i hi hq'.2 j hj hj')
  rw [h.near_eq hp,Finset.card_biUnion hd]
  calc
    _ = ∑ _i ∈ p.sites, D := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hm : p ∈ through T i := Finset.mem_filter.mpr ⟨hp,hi⟩
      rw [Finset.card_erase_of_mem hm,hr p hp i hi,Nat.add_sub_cancel]
    _ = _ := by simp [p.sites_card]

end Qatlib.Papers.QAOABddOcc14.MainResults.Incidence
