/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportResponse.Isolated

@[expose] public section

/-!
# Disconnected physical supports have vanishing coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportResponse

open Finset
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion
open Qatlib.Papers.QImagTime19.MainResults.SupportSeries

variable {ι : Type} [DecidableEq ι] {P Q D E B : Finset ι}
  {i : ι} {a : ι → Finset ι} {d : ℕ} {b : ℝ}
variable {U : Finset ι} {w : ι → ℝ} {X : Finset ι → Finset ι → ℂ}
variable {J : Type} [DecidableEq J] {S T : Finset J} {label : ι → J}

variable {start : Finset J} {links : J → Finset J}

/-- Every label in S is reachable from the starting neighborhood,
using intermediate labels in S. The criterion includes the empty set. -/
def Attached (start : Finset J) (links : J → Finset J) (S : Finset J) : Prop :=
  ∀ T ⊆ S, S ∩ (start ∪ neighbors links T) ⊆ T → S ⊆ T

/-- Abstract adjacency only has to cover the actual temporal overlaps.
A physical label may be shared by many temporal positions. -/
theorem disconnected (hw : Weak U a w b) (hx : Laws U a w X)
    (hd : D ⊆ U) (hp : i ∉ D)
    (hs : ∀ j ∈ D, j ∈ a i → label j ∈ start)
    (hl : ∀ j ∈ D, ∀ k ∈ D, k ∈ a j → label k ∈ links (label j))
    (hn : ¬ Attached start links S) :
    coeff (profile label X {i} D) S = 0 := by
  unfold Attached at hn
  push Not at hn
  obtain ⟨T,_,ht,he⟩ := hn
  obtain ⟨z,hz,hz'⟩ := not_subset.mp he
  let I := insert i (select label D T)
  have hi : {i} ⊆ I := singleton_subset_iff.mpr (mem_insert_self _ _)
  have hp' : Disjoint {i} D := disjoint_singleton_left.mpr hp
  have reduce (R : Finset J) (hR : R ⊆ S) :
      profile label X {i} D R = X {i} (select label D R ∩ I) := by
    have h := subset label D R
    refine closed hw hx (h.trans hd) (Disjoint.mono_right h hp') hi ?_
    intro j hj k hk ha
    obtain ⟨hk,hk'⟩ := chosen.mp hk
    apply mem_insert_of_mem
    refine chosen.mpr ⟨hk,ht (mem_inter.mpr ⟨hR hk',?_⟩)⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact mem_union_left _ (hs k hk ha)
    obtain ⟨hj,hj'⟩ := chosen.mp hj
    exact mem_union_right _ (mem_neighbors.mpr ⟨_,hj',hl _ hj k hk ha⟩)
  apply ignored _ hz
  intro R hR
  rw [reduce _ (insert_subset hz hR),reduce R hR]
  congr 1
  ext j
  simp only [mem_inter,chosen,mem_insert]
  constructor
  · rintro ⟨⟨hj,he'|hh⟩,hj'⟩
    · rcases mem_insert.mp hj' with rfl|h
      · exact (hp hj).elim
      · exact (hz' (he' ▸ (chosen.mp h).2)).elim
    exact ⟨⟨hj,hh⟩,hj'⟩
  · exact fun h => ⟨⟨h.1.1,Or.inr h.1.2⟩,h.2⟩

end Qatlib.Papers.QImagTime19.MainResults.SupportResponse
