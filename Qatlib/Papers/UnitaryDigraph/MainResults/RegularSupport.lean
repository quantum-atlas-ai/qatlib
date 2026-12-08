/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.UnitaryDigraph.MainResults.RegularComponents
public import Qatlib.Papers.UnitaryDigraph.MainResults.CompleteLoopless

/-!
# Unitary support of disconnected strongly regular graphs

The positive-degree strongly regular family discussed before Remark 6 of
[Severini2003] has equal clique components. Its original adjacency pattern,
and every pattern obtained by permuting its rows and columns independently,
is unitary exactly at degree one and at degrees at least three.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Permutation
open Qatlib.Papers.UnitaryDigraph.MainResults.CompleteLoopless
open Qatlib.Papers.UnitaryDigraph.MainResults.RegularComponents

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph
open Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular

namespace Qatlib.Papers.UnitaryDigraph.MainResults.RegularSupport

/-- A disconnected strongly regular graph of positive degree supports a unitary
matrix exactly when its degree is one or at least three. -/
theorem disconnected_unitary_iff {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (regular : G.IsSRGWith n k ℓ μ) (degree_pos : 0 < k)
    (disconnected : ∃ u v, ¬ G.Reachable u v) :
    IsUnitaryDigraph (⟨G.Adj⟩ : Digraph V) ↔ k = 1 ∨ 3 ≤ k := by
  obtain ⟨r, hr, e, shape⟩ := (disconnected_iff_clique_union regular).mp disconnected
  have reindex : PermEquivalentTo (⟨G.Adj⟩ : Digraph V) (cliqueUnion r (k + 1)) :=
    ⟨e, e, fun u v => (shape u v).symm⟩
  rw [lemma2 reindex, clique_union_unitary_iff]
  omega

/-- Independent row and column permutations preserve the exact degree
criterion in the disconnected strongly regular family. -/
theorem permuted_disconnected_unitary_iff {V W : Type}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (regular : G.IsSRGWith n k ℓ μ) (degree_pos : 0 < k)
    (disconnected : ∃ u v, ¬ G.Reachable u v) (D : Digraph W)
    (reindexed : PermEquivalentTo D (⟨G.Adj⟩ : Digraph V)) :
    IsUnitaryDigraph D ↔ k = 1 ∨ 3 ≤ k :=
  (lemma2 reindexed).trans (disconnected_unitary_iff regular degree_pos disconnected)

/-- In a symmetric graph the simultaneous bad-set condition excludes an
outgoing bad set, because the incoming neighborhoods are identical. -/
private theorem symmetric_out_quadrangular {V : Type} {D : Digraph V}
    (symmetric : ∀ i j, D.Adj i j ↔ D.Adj j i) (strong : StronglyQuadrangular D) :
    OutQuadrangular D := by
  apply outQuadrangular_of_outSQ
  rintro ⟨S, T, small, meet, subset⟩
  have nbr (i : V) : D.inNbrs i = D.outNbrs i := by
    ext j
    simpa only [mem_outNbrs, mem_inNbrs] using symmetric j i
  have others (i : V) : D.inNbrsOthers S i = D.outNbrsOthers S i := by
    simp only [inNbrsOthers, outNbrsOthers, nbr]
  apply strong
  refine ⟨S, T, T, small, small, meet, subset, ?_, ?_⟩
  · simpa only [nbr, others] using meet
  · simpa only [nbr] using subset

/-- The conclusion of Remark 6 holds under the preceding disconnected
strongly regular hypothesis, with strong quadrangularity on the actual graph. -/
theorem strongly_regular_remark_six {V W : Type}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (regular : G.IsSRGWith n k ℓ μ) (degree_pos : 0 < k)
    (disconnected : ∃ u v, ¬ G.Reachable u v)
    (strong : StronglyQuadrangular (⟨G.Adj⟩ : Digraph V)) (D : Digraph W)
    (reindexed : PermEquivalentTo D (⟨G.Adj⟩ : Digraph V)) :
    IsUnitaryDigraph D := by
  apply (permuted_disconnected_unitary_iff regular degree_pos disconnected D reindexed).mpr
  by_contra inadmissible
  have two : k = 2 := by omega
  subst k
  have quadrangular := symmetric_out_quadrangular (D := (⟨G.Adj⟩ : Digraph V)) G.adj_comm strong
  obtain ⟨r, hr, e, shape⟩ := (disconnected_iff_clique_union regular).mp disconnected
  let block : Fin r := ⟨0, by omega⟩
  let a := e.symm (0, block)
  let b := e.symm (1, block)
  let c := e.symm (2, block)
  have ea : e a = (0, block) := e.apply_symm_apply _
  have eb : e b = (1, block) := e.apply_symm_apply _
  have ec : e c = (2, block) := e.apply_symm_apply _
  have ab : a ≠ b := by
    intro h
    have h' := congrArg (fun x => (e x).1) h
    rw [ea, eb] at h'
    exact (by decide : (0 : Fin 3) ≠ 1) h'
  let H : Digraph V := ⟨G.Adj⟩
  have one : H.outNbrs a ∩ H.outNbrs b = {c} := by
    ext x
    simp only [Set.mem_inter_iff, mem_outNbrs, Set.mem_singleton_iff]
    change (G.Adj a x ∧ G.Adj b x) ↔ x = c
    rw [shape, shape, ea, eb]
    constructor
    · rintro ⟨⟨same, not_zero⟩, ⟨_, not_one⟩⟩
      apply e.injective
      rw [ec]
      refine Prod.ext (Fin.ext ?_) same.symm
      have h0 : (e x).1.val ≠ 0 := fun h => not_zero (Fin.ext h.symm)
      have h1 : (e x).1.val ≠ 1 := fun h => not_one (Fin.ext h.symm)
      have bound := (e x).1.isLt
      change (e x).1.val = 2
      omega
    · rintro rfl
      rw [ec]
      exact ⟨⟨rfl, (by decide : (0 : Fin 3) ≠ 2)⟩, ⟨rfl, (by decide : (1 : Fin 3) ≠ 2)⟩⟩
  have contradict := quadrangular a b ab
  change (H.outNbrs a ∩ H.outNbrs b).ncard ≠ 1 at contradict
  rw [one, Set.ncard_singleton] at contradict
  exact contradict rfl

end Qatlib.Papers.UnitaryDigraph.MainResults.RegularSupport
