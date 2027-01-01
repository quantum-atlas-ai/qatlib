/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Edges
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# Connected two-regular inputs

All vertices in any cycle already have both neighbors in that cycle.
Consequently every shortest cycle contains the full vertex set of a
connected two-regular graph, and the ring labeling works on any type.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hd : G.IsRegularOfDegree 2)
include hd

/-- The ring has one edge per vertex, counted without orientations. -/
theorem edge_number [Fintype G.edgeSet] : G.edgeFinset.card = Fintype.card V := by
  classical
  have he : ∑ v, G.degree v = 2 * G.edgeFinset.card := by
    convert! G.sum_degrees_eq_twice_card_edges using 1
    · congr 2
      funext v
      congr 1
      exact Subsingleton.elim _ _
    · congr 3
      exact Subsingleton.elim _ _
  simp only [hd.degree_eq,Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  omega

variable (hc : G.Connected)
include hc

omit [Fintype V] in
/-- Both neighbors of each image point are already in the cycle,
so walking to any point in the ambient connected graph stays in the image. -/
theorem cycle_surjective {n : ℕ} (f : (cycleGraph (n+3)).Copy G) :
    Function.Surjective f.toHom := by
  classical
  have hs (i : Fin (n+3)) :
      ((cycleGraph (n+3)).neighborFinset i).image f.toHom = G.neighborFinset (f.toHom i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
      exact (G.mem_neighborFinset _ _).mpr
        (f.toHom.map_rel' (((cycleGraph (n+3)).mem_neighborFinset _ _).mp hx))
    · rw [Finset.card_image_of_injective _ f.injective,card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree,hd,cycleGraph_degree_three_le]
  have reach {a b : V} (q : G.Walk a b) : a ∈ Set.range f.toHom → b ∈ Set.range f.toHom := by
    induction q with
    | nil => exact id
    | @cons a b c e _ ih =>
      rintro ⟨i,rfl⟩
      have hb := (G.mem_neighborFinset _ _).mpr e
      rw [← hs i] at hb
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
      exact ih ⟨j,hj⟩
  intro x
  obtain ⟨q⟩ := hc (f.toHom 0) x
  exact reach q (Set.mem_range_self _)

/-- A connected two-regular graph has a cyclic listing through all
vertices, with its length equal to the girth. -/
theorem cycle_exists [Fintype G.edgeSet] :
    ∃ n, ∃ f : (cycleGraph (n+3)).Copy G,
      Function.Surjective f.toHom ∧ G.girth = n+3 ∧ Fintype.card V = n+3 := by
  have h : ¬G.IsAcyclic := by
    intro ha
    have ht := (show G.IsTree from ⟨hc,ha⟩).card_edgeFinset
    rw [edge_number hd] at ht
    omega
  have h₃ := three_le_girth h
  let n := G.girth - 3
  have hn : n + 3 = G.girth := Nat.sub_add_cancel h₃
  obtain ⟨a,q,hq,hl⟩ := exists_girth_eq_length.mpr h
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (show 2 < n+3 by omega)).mpr
    ⟨a,q,hq,(hn.trans hl).symm⟩
  have hs := cycle_surjective hd hc f
  refine ⟨n,f,hs,hn.symm,?_⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective f.toHom ⟨f.injective,hs⟩)).symm

/-- For a connected two-regular graph the girth is the entire ring length. -/
theorem girth_eq [Fintype G.edgeSet] : G.girth = Fintype.card V := by
  obtain ⟨_,_,_,hg,hn⟩ := cycle_exists hd hc
  exact hg.trans hn.symm

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
