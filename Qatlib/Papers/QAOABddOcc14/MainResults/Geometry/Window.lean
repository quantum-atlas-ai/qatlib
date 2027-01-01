/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Degree
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Dependency windows for the second moment in Equation (56)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Incidence

variable {n : ℕ}

variable {T : Finset (Triple n)} {p q : Triple n} {D : ℕ}

/-- All bits touched by the surviving signs at a central equation. -/
def footprint (T : Finset (Triple n)) (p : Triple n) :=
  p.sites ∪ (near T p).biUnion fun q => q.sites \ p.sites

/-- The footprint uses at most six new bits per residual unit of degree. -/
theorem footprint_card (hb : bounded T D) (hp : p ∈ T) :
    (footprint T p).card ≤ 6*D+3 := by
  have hq (q : Triple n) (h : q ∈ near T p) : (q.sites \ p.sites).card = 2 := by
    have he := Finset.card_sdiff_add_card_inter q.sites p.sites
    rw [q.sites_card,(mem_near T p q |>.mp h).2] at he
    omega
  calc
    _ ≤ p.sites.card + ((near T p).biUnion fun q => q.sites \ p.sites).card :=
      Finset.card_union_le _ _
    _ ≤ 3 + ∑ q ∈ near T p, (q.sites \ p.sites).card := by
      rw [p.sites_card]
      exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ = 3 + ∑ _q ∈ near T p, 2 := by rw [Finset.sum_congr rfl hq]
    _ ≤ _ := by
      simp only [Finset.sum_const,smul_eq_mul]
      have := near_card hb hp
      omega

/-- All sites of a contributing term belong to the footprint. -/
theorem in_footprint (hr : q ∈ group T p) : q.sites ⊆ footprint T p := by
  intro i hi
  apply Finset.mem_union.mpr
  by_cases hm : i ∈ p.sites
  · exact Or.inl hm
  right
  rcases Finset.mem_insert.mp hr with he|hq
  · exact (hm (he ▸ hi)).elim
  exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_sdiff.mpr ⟨hi,hm⟩⟩

/-- Potentially correlated centers in one row of the covariance sum. -/
def window (T : Finset (Triple n)) (p : Triple n) :=
  (footprint T p).biUnion (through T)

/-- The row bound from the paragraph after Equation (57). -/
theorem window_card (hb : bounded T D) (hp : p ∈ T) :
    (window T p).card ≤ (6*D+3)*(D+1) := by
  calc
    _ ≤ ∑ i ∈ footprint T p, (through T i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ footprint T p, (D+1) := Finset.sum_le_sum fun i _ => hb i
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (footprint_card hb hp)

/-- Outside the window, the two signals use disjoint coefficient sets. -/
theorem separated (hq : q ∈ T) (hout : q ∉ window T p) :
    Disjoint (group T p) (group T q) := by
  refine Finset.disjoint_left.mpr fun a ha hb => hout ?_
  have hi : (a.sites ∩ q.sites).Nonempty := by
    rcases Finset.mem_insert.mp hb with he|he
    · rw [he,Finset.inter_self]
      exact Finset.card_pos.mp (by rw [q.sites_card];decide)
    · exact Finset.card_pos.mp (by rw [((mem_near _ _ _).mp he).2];decide)
  obtain ⟨i,h⟩ := hi
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_inter.mp h
  exact Finset.mem_biUnion.mpr
    ⟨i,in_footprint ha hi₁,Finset.mem_filter.mpr ⟨hq,hi₂⟩⟩

end Qatlib.Papers.QAOABddOcc14.MainResults.Incidence
