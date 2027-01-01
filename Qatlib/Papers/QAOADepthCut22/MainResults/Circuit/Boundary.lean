/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Radius
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-!
# Outer edges and the induced-subgraph wording

The restriction on p. 8 of arXiv:2110.14206v3 uses the word
*induced*. At every positive depth `p` the cycle on `2p+2` vertices
satisfies the strict girth assumption, yet its radius-`p` vertex set
is the entire graph. The relevant edges instead obey `treeEdges_iff`.
This point concerns the subgraph description and leaves the finite
iteration intact.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open SimpleGraph
open scoped ENat

variable {V : Type} {G : SimpleGraph V} {p k : ℕ} {u v w x : V}

private theorem onto {m n : ℕ} (f : (cycleGraph (m+3)).Copy (cycleGraph (n+3))) :
    Function.Surjective f.toHom := by
  let A := cycleGraph (m+3)
  let B := cycleGraph (n+3)
  have hs (i : Fin (m+3)) : (A.neighborFinset i).image f.toHom =
      B.neighborFinset (f.toHom i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
      exact (B.mem_neighborFinset _ _).mpr (f.toHom.map_rel' ((A.mem_neighborFinset _ _).mp hx))
    · rw [Finset.card_image_of_injective _ f.injective,card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree,show B.degree _ = 2 from cycleGraph_degree_three_le,
        show A.degree _ = 2 from cycleGraph_degree_three_le]
  have reach {a b : Fin (n+3)} (q : B.Walk a b) :
      (∃ i, f.toHom i = b) → ∃ i, f.toHom i = a := by
    induction q with
    | nil => exact id
    | @cons a b c e q ih =>
      intro hc
      obtain ⟨i,rfl⟩ := ih hc
      have ha := (B.mem_neighborFinset _ _).mpr e.symm
      rw [← hs i] at ha
      obtain ⟨j,-,hj⟩ := Finset.mem_image.mp ha
      exact ⟨j,hj⟩
  intro x
  obtain ⟨q⟩ := preconnected_cycleGraph x (f.toHom 0)
  exact reach q ⟨0,rfl⟩

private theorem cycle_girth (n : ℕ) : (cycleGraph (n+3)).girth = n+3 := by
  have hc := cycleGraph.isCycle_cycle (n := n)
  have h : ¬(cycleGraph (n+3)).IsAcyclic := fun ha => ha _ hc
  refine le_antisymm (hc.girth_le_length.trans_eq cycleGraph.length_cycle) ?_
  have h₃ := three_le_girth h
  let m := (cycleGraph (n+3)).girth - 3
  have hm : m+3 = (cycleGraph (n+3)).girth := Nat.sub_add_cancel h₃
  obtain ⟨a,q,hq,hl⟩ := exists_girth_eq_length.mpr h
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (show 2 < m+3 by omega)).mpr
    ⟨a,q,hq,(hm.trans hl).symm⟩
  rw [← hm]
  simpa using! Fintype.card_le_of_surjective f.toHom (onto f)

/-- At `p = k+1`, every edge of the `2p+2` cycle has a cyclic
induced neighbourhood. In particular this covers `p = 1` and the
`p = 2` example of Sect. 4.1. -/
theorem cycle_boundary (k : ℕ) :
    let G := cycleGraph (2*k+4)
    G.IsRegularOfDegree (1+1) ∧ G.girth = 2*(k+1)+2 ∧ LargeGirth G (k+1) ∧
    ∀ u v, G.Adj u v → sitesAt G (k+1) u v = Finset.univ ∧
      ¬ (G.induce (↑(sitesAt G (k+1) u v) : Set (Fin (2*k+4)))).IsAcyclic := by
  intro G
  have hreg : G.IsRegularOfDegree (1+1) := fun _ => cycleGraph_degree_three_le
  have hlen : G.girth = 2*(k+1)+2 := (cycle_girth (2*k+1)).trans (by omega)
  have hg : LargeGirth G (k+1) := largeGirth_of_girth (by omega)
  refine ⟨hreg,hlen,hg,?_⟩
  intro u v h
  have hs : sitesAt G (k+1) u v = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [sitesAt_card hg hreg h]
    simp
    omega
  refine ⟨hs,?_⟩
  rw [hs,Finset.coe_univ,G.induceUnivIso.isAcyclic_iff,← girth_eq_zero,hlen]
  omega

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
