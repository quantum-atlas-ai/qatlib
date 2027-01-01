/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Model
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

@[expose] public section

/-!
# Oriented indices for the unoriented ring edges

A simple ring has at least three vertices. The type `Fin (n+3)`
lets the closing edge use the same addition as every other edge.
Each index gives exactly one unordered MaxCut clause.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {n : ℕ}

/-- All the cycles considered here satisfy both hypotheses of Section IV. -/
theorem connected_regular (n : ℕ) :
    (cycleGraph (n+3)).Connected ∧ (cycleGraph (n+3)).IsRegularOfDegree 2 :=
  ⟨connected_cycleGraph_add_one,fun _ => cycleGraph_degree_three_le⟩

/-- A cycle edge can be traversed forward or backward by one. -/
theorem adj_iff {i j : Fin (n+3)} :
    (cycleGraph (n+3)).Adj i j ↔ i = j+1 ∨ j = i+1 := by
  rw [cycleGraph_adj,sub_eq_iff_eq_add',sub_eq_iff_eq_add']

/-- The physical edge joining a vertex to its successor, including wraparound. -/
def edge (i : Fin (n+3)) : ↥(cycleGraph (n+3)).edgeFinset :=
  ⟨s(i,i+1),by rw [mem_edgeFinset,mem_edgeSet,adj_iff]; exact Or.inr rfl⟩

/-- The nondegeneracy bound n+3 excludes revisiting the same vertex in two moves. -/
theorem two_steps (i : Fin (n+3)) : i + 1 + 1 ≠ i := by
  rw [add_assoc]
  exact fun h => (show (1:Fin (n+3))+1 ≠ 0 from ne_of_beq_false rfl) (add_eq_left.mp h)

/-- The edge indices are distinct even when directions are forgotten. -/
theorem edge_injective : Function.Injective (@edge n) := by
  intro i j h
  have hs := congrArg Subtype.val h
  change s(i,i+1) = s(j,j+1) at hs
  rcases Sym2.eq_iff.mp hs with ⟨h,_⟩|⟨h,g⟩
  · exact h
  · rw [h] at g
    exact (two_steps j g).elim

/-- Every original unordered edge has an index in the cycle. -/
theorem edge_surjective : Function.Surjective (@edge n) := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [mem_edgeFinset,mem_edgeSet,adj_iff] at he
    rcases he with rfl|rfl
    · exact ⟨j,Subtype.ext Sym2.eq_swap⟩
    · exact ⟨i,rfl⟩

/-- The bijection from sites to the actual edge set used by the program. -/
def indices (n : ℕ) : Fin (n+3) ≃ ↥(cycleGraph (n+3)).edgeFinset :=
  Equiv.ofBijective edge ⟨edge_injective,edge_surjective⟩

/-- The number of ring clauses equals the number of vertices. -/
theorem card_edges (n : ℕ) : (cycleGraph (n+3)).edgeFinset.card = n+3 := by
  simpa only [Fintype.card_coe,Fintype.card_fin] using (Fintype.card_congr (indices n)).symm

/-- Replace the true edge sum by the single cyclic list of root edges. -/
theorem sum_edges (f : Sym2 (Fin (n+3)) → ℝ) :
    ∑ e ∈ (cycleGraph (n+3)).edgeFinset, f e = ∑ i : Fin (n+3), f s(i,i+1) := by
  rw [← Finset.sum_attach]
  exact ((indices n).sum_comp (fun e => f e.val)).symm

/-- The measured cut counts changes of Boolean value around the ring. -/
theorem cut_eq (x : Fin (n+3) → Bool) :
    cut (cycleGraph (n+3)).edgeFinset x =
      ∑ i : Fin (n+3), if x i = x (i+1) then 0 else 1 := by
  rw [cut,sum_edges]
  simp only [cut_indicator]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
