/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Local

@[expose] public section

/-!
# Disjoint one-layer regions on a ring

Partition the ordered vertices into complete blocks of four and
a possible remainder. The middle edge in each block has its
entire depth-one neighborhood inside that block.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {n : ℕ} {x y z : V}

private theorem half_subset (hd : G.IsRegularOfDegree 2)
    (hy : G.Adj x y) (hz : G.Adj x z) (hne : y ≠ z) :
    branch G 1 y x ⊆ ({x,z} : Finset V) := by
  have he : G.neighborFinset x = {y,z} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,hy,hz]
    · rw [card_neighborFinset_eq_degree,hd,Finset.card_pair hne]
  simp [branch,children,he,hne]

private def pos (i : Fin ((n+3)/4)) (j : Fin 4) : Fin (n+3) :=
  ⟨4*i.val+j.val,by omega⟩

private theorem next_pos (i : Fin ((n+3)/4)) {j k : Fin 4} (h : j.val+1 = k.val) :
    pos i k = pos i j + 1 := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt']
  · simp only [pos]
    omega
  · simp only [pos]
    omega

variable (f : (cycleGraph (n+3)).Copy G)

private theorem block_cone (hd : G.IsRegularOfDegree 2) (i : Fin ((n+3)/4)) :
    let r := fun j => f.toHom (pos i j)
    G.Adj (r 1) (r 2) ∧ sitesAt G 1 (r 1) (r 2) ⊆ Finset.univ.image r := by
  intro r
  have ha : G.Adj (r 0) (r 1) := f.toHom.map_rel' (adj_iff.mpr (Or.inr (next_pos i rfl)))
  have hb : G.Adj (r 1) (r 2) := f.toHom.map_rel' (adj_iff.mpr (Or.inr (next_pos i rfl)))
  have hc : G.Adj (r 2) (r 3) := f.toHom.map_rel' (adj_iff.mpr (Or.inr (next_pos i rfl)))
  have hn : Function.Injective r := by
    intro j k h
    have he := congrArg Fin.val (f.injective h)
    simp only [pos] at he
    exact Fin.ext (Nat.add_left_cancel he)
  have hm (j) : r j ∈ Finset.univ.image r := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨hb,Finset.union_subset ?_ ?_⟩
  · exact (half_subset hd hb ha.symm (hn.ne (by decide))).trans
      (Finset.insert_subset_iff.mpr ⟨hm _,Finset.singleton_subset_iff.mpr (hm _)⟩)
  · exact (half_subset hd hb.symm hc (hn.ne (by decide))).trans
      (Finset.insert_subset_iff.mpr ⟨hm _,Finset.singleton_subset_iff.mpr (hm _)⟩)

/-- At least floor(N/4) actual edges have mutually disjoint one-layer
measurement supports, independently of the parity of the ring. -/
theorem separated_edges [Fintype V] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2)
    (hc : G.Connected) :
    ∃ u v : Fin (Fintype.card V / 4) → V, (∀ i, G.Adj (u i) (v i)) ∧
      ∀ i j, i ≠ j → Disjoint (sitesAt G 1 (u i) (v i)) (sitesAt G 1 (u j) (v j)) := by
  obtain ⟨m,g,_,_,hm⟩ := cycle_exists hd hc
  rw [hm]
  refine ⟨fun i => g.toHom (pos i 1),fun i => g.toHom (pos i 2),
    fun i => (block_cone g hd i).1,?_⟩
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro a hi hj
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ((block_cone g hd i).2 hi)
  obtain ⟨c,_,he⟩ := Finset.mem_image.mp ((block_cone g hd j).2 hj)
  have hv := congrArg Fin.val (g.injective he)
  simp only [pos] at hv
  exact hij (Fin.ext (by omega))

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
