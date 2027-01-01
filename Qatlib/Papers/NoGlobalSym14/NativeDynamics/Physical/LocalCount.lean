/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.ParamFacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local neighbor intersections give a stronger parameter bound

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
variable {n k l m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V}

/-- A missing edge with a common neighbor exists whenever both
nontrivial cells are present and the nonedge parameter is positive. -/
theorem wedge (h : G.IsSRGWith n k l m) (hb : k+1 < n) (hm : 0 < m) :
    ∃ x u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.Adj x u ∧ G.Adj x v := by
  obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (h.card.symm ▸ (by omega : 0 < n))
  have hc : (insert u (G.neighborFinset u)).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      card_neighborFinset_eq_degree,h.regular.degree_eq,Finset.card_univ,h.card]
    exact hb
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert,mem_neighborFinset,not_or] at hv
  have hp : 0 < Fintype.card (G.commonNeighbors u v) := by
    rw [h.of_not_adj (Ne.symm hv.1) hv.2]
    exact hm
  obtain ⟨⟨x,hx⟩⟩ := Fintype.card_pos_iff.mp hp
  exact ⟨x,u,v,Ne.symm hv.1,hv.2,(G.mem_commonNeighbors.mp hx).1.symm,
    (G.mem_commonNeighbors.mp hx).2.symm⟩

/-- For two nonadjacent neighbors u and v of x, the union of their
local neighborhoods omits both u and v. Their intersection omits x. -/
theorem packing (h : G.IsSRGWith n k l m) (hne : u ≠ v)
    (hn : ¬ G.Adj u v) (hu : G.Adj w u) (hv : G.Adj w v) : 2*l + 3 ≤ k + m := by
  let A := (G.commonNeighbors w u).toFinset
  let B := (G.commonNeighbors w v).toFinset
  have ha : A.card = l := by unfold A; rw [Set.toFinset_card,h.of_adj w u hu]
  have hb : B.card = l := by unfold B; rw [Set.toFinset_card,h.of_adj w v hv]
  have su : u ∉ A ∪ B := by
    simp [A,B,mem_commonNeighbors,show ¬ G.Adj v u from fun z => hn z.symm]
  have sv : v ∉ A ∪ B := by simp [A,B,mem_commonNeighbors,hn]
  have st : insert u (insert v (A ∪ B)) ⊆ G.neighborFinset w := by
    intro y hy
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert,Finset.mem_union,A,B,Set.mem_toFinset,mem_commonNeighbors] at hy
    rcases hy with rfl|rfl|hh|hh
    · exact hu
    · exact hv
    · exact hh.1
    · exact hh.1
  have he := Finset.card_le_card st
  rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert,not_or] using And.intro hne su),
    Finset.card_insert_of_notMem sv,card_neighborFinset_eq_degree,h.regular.degree_eq] at he
  have sw : w ∉ A ∩ B := by simp [A,mem_commonNeighbors]
  have si : insert w (A ∩ B) ⊆ (G.commonNeighbors u v).toFinset := by
    intro y hy
    rw [Set.mem_toFinset,mem_commonNeighbors]
    simp only [Finset.mem_insert,Finset.mem_inter,A,B,Set.mem_toFinset,mem_commonNeighbors] at hy
    rcases hy with rfl|hh
    · exact ⟨hu.symm,hv.symm⟩
    exact ⟨hh.1.2,hh.2.2⟩
  have hi := Finset.card_le_card si
  rw [Finset.card_insert_of_notMem sw,Set.toFinset_card,h.of_not_adj hne hn] at hi
  have hs := Finset.card_union_add_card_inter A B
  omega

/-- A feasibility condition coming from actual vertices. It is stronger
than the scalar feasibility condition used for the second case. -/
theorem local_bound (h : G.IsSRGWith n k l m) (hb : k+1 < n) (hm : 0 < m) :
    2*l+3 ≤ k+m := by
  obtain ⟨_,_,_,hne,hn,hu,hv⟩ := wedge h hb hm
  exact packing h hne hn hu hv

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
