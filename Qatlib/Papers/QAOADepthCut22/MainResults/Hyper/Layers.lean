/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.ShortPaths
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Branches and children of a hyperedge neighborhood

At each expansion before depth p the exposed sites partition
the next edge layer into batches of D. Those edges partition the
next site layer into batches of k = q−1. Both conclusions follow
from regularity, uniformity and the Berge girth condition.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
variable (H : E → Finset V) (r : E) (t : ℕ)

/-- Edges reached for the first time from site v. -/
def outward (v : V) := starAt H v \ edges H r t

/-- New sites reached along e. -/
def children (e : E) := H e \ vertices H r t

/-- All the new branches are accounted for by the current frontier. -/
theorem layer_union : branches H r t = (front H r t).biUnion (outward H r t) := by
  ext e
  constructor
  · intro he
    have h := Finset.mem_sdiff.mp he
    obtain ⟨v,hv,hve⟩ := (mem_next H r).mp h.1
    exact Finset.mem_biUnion.mpr ⟨v,branch_front H r he hv hve,
      Finset.mem_sdiff.mpr ⟨(mem_starAt H).mpr hve,h.2⟩⟩
  · intro h
    obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨he',hn⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨(mem_next H r).mpr
      ⟨v,(Finset.mem_sdiff.mp hv).1,(mem_starAt H).mp he'⟩,hn⟩

/-- All the new sites belong to children of the new branches. -/
theorem children_union :
    front H r (t+1) = (branches H r t).biUnion (children H r t) := by
  ext v
  rw [front,earlier,Finset.mem_sdiff]
  constructor
  · rintro ⟨hv,hn⟩
    obtain ⟨e,he,hev⟩ := (mem_vertices H r).mp hv
    have he' : e ∉ edges H r t := fun h => hn ((mem_vertices H r).mpr ⟨e,h,hev⟩)
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,he'⟩,
      Finset.mem_sdiff.mpr ⟨hev,hn⟩⟩
  · intro h
    obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hev,hn⟩ := Finset.mem_sdiff.mp hv
    exact ⟨(mem_vertices H r).mpr ⟨e,(Finset.mem_sdiff.mp he).1,hev⟩,hn⟩

variable {H r t} {D k p : ℕ} {e a : E} {v : V}

/-- Outward edges from an exposed site belong to the next layer. -/
theorem branch_mem (hv : v ∈ front H r t) (he : e ∈ outward H r t v) :
    e ∈ branches H r t := by
  rw [layer_union]
  exact Finset.mem_biUnion.mpr ⟨v,hv,he⟩

variable (hu : uniform H k) (hg : largeGirth H p) (ht : t < p)
include hu hg ht

/-- Each exposed site has exactly D new incident edges. -/
theorem outward_card (hd : regular H D) (hv : v ∈ front H r t) :
    (outward H r t v).card = D := by
  obtain ⟨a,ha,hva⟩ := (mem_vertices H r).mp (Finset.mem_sdiff.mp hv).1
  have heq : outward H r t v = (starAt H v).erase a := by
    ext b
    rw [outward,Finset.mem_sdiff,Finset.mem_erase,mem_starAt]
    constructor
    · exact fun h => ⟨fun he => h.2 (he ▸ ha),h.1⟩
    · exact fun h => ⟨h.2,fun hb =>
        h.1 (unique_edge hu hg ht.le hv hb h.2 ha hva)⟩
  rw [heq,Finset.card_erase_of_mem ((mem_starAt H).mpr hva),hd v,Nat.add_sub_cancel]

/-- The fibers of the frontier-to-branch partition are disjoint. -/
theorem outward_disjoint :
    Set.PairwiseDisjoint (↑(front H r t)) (outward H r t) := by
  intro v hv u hu' hne
  refine Finset.disjoint_left.mpr fun e he he' => ?_
  exact hne (unique_site hu hg ht (branch_mem hv he) (Finset.mem_sdiff.mp hv).1
    ((mem_starAt H).mp (Finset.mem_sdiff.mp he).1) (Finset.mem_sdiff.mp hu').1
    ((mem_starAt H).mp (Finset.mem_sdiff.mp he').1))

/-- Exactly one old site belongs to a new edge. -/
theorem old_singleton (he : e ∈ branches H r t) (hv : v ∈ vertices H r t) (hve : v ∈ H e) :
    H e ∩ vertices H r t = {v} := by
  ext u
  rw [Finset.mem_inter,Finset.mem_singleton]
  exact ⟨fun h => unique_site hu hg ht he h.2 h.1 hv hve,by rintro rfl;exact ⟨hve,hv⟩⟩

/-- Removing the unique incident parent leaves precisely the children. -/
theorem children_erase (he : e ∈ branches H r t) (hv : v ∈ vertices H r t) (hve : v ∈ H e) :
    children H r t e = (H e).erase v := by
  ext u
  rw [children,Finset.mem_sdiff,Finset.mem_erase]
  exact ⟨fun h => ⟨fun h' => h.2 (h' ▸ hv),h.1⟩,
    fun h => ⟨h.2,fun hm => h.1 (unique_site hu hg ht he hm h.2 hv hve)⟩⟩

/-- There are k distinct children on each new edge. -/
theorem children_card (he : e ∈ branches H r t) :
    (children H r t e).card = k := by
  obtain ⟨v,hv,hve⟩ := (mem_next H r).mp (Finset.mem_sdiff.mp he).1
  rw [children_erase hu hg ht he hv hve,Finset.card_erase_of_mem hve,hu e,Nat.add_sub_cancel]

/-- A child is absent from every other retained edge. -/
theorem child_unique (he : e ∈ branches H r t) (hv : v ∈ children H r t e)
    (ha : a ∈ edges H r (t+1)) (hva : v ∈ H a) : e = a := by
  have h : v ∈ front H r (t+1) := by
    rw [children_union]
    exact Finset.mem_biUnion.mpr ⟨e,he,hv⟩
  exact unique_edge hu hg ht h (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp hv).1 ha hva

/-- Different new edges have disjoint sets of children. -/
theorem children_disjoint :
    Set.PairwiseDisjoint (↑(branches H r t)) (children H r t) := by
  intro e he a ha hne
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  exact hne (child_unique hu hg ht he hv (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hv').1)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
