/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Ratio
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The connected cubic example K₃,₃

All nine edges have tree neighborhoods at depth one. The expected
objective is strictly below seven even at its optimum. The actual
cut scores are integers and the printed ratio requires at least seven.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic.K33

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open scoped Classical

/-- Two marked parts of three vertices each. -/
abbrev Vertex := Fin 3 ⊕ Fin 3

/-- Complete bipartite graph on these two parts. -/
abbrev graph : SimpleGraph Vertex := completeBipartiteGraph (Fin 3) (Fin 3)

private theorem cross (i j : Fin 3) : graph.Adj (.inl i) (.inr j) := by
  simp [graph,completeBipartiteGraph_adj]

/-- This example respects the connectivity hypothesis of Section V. -/
theorem connected : graph.Connected := by
  have reach (v : Vertex) : graph.Reachable v (.inl 0) := by
    cases v with
    | inl i => exact (cross i 0).reachable.trans (cross 0 0).symm.reachable
    | inr j => exact (cross 0 j).symm.reachable
  exact ⟨fun v w => (reach v).trans (reach w).symm⟩

/-- Every vertex has exactly three neighbors. -/
theorem regular : graph.IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  cases v with
  | inl i =>
    have he : graph.neighborFinset (.inl i) = Finset.univ.image Sum.inr := by
      ext x
      cases x <;> simp [graph,completeBipartiteGraph_adj]
    rw [he,Finset.card_image_of_injective _ Sum.inr_injective]
    simp
  | inr j =>
    have he : graph.neighborFinset (.inr j) = Finset.univ.image Sum.inl := by
      ext x
      cases x <;> simp [graph,completeBipartiteGraph_adj]
    rw [he,Finset.card_image_of_injective _ Sum.inl_injective]
    simp

/-- Every edge has zero common neighbors, so it gives a g6 term. -/
theorem common_zero (e : Sym2 Vertex) (he : e ∈ graph.edgeFinset) :
    commonCount graph e = 0 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [commonCount_mk,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro c
    cases a <;> cases b <;> cases c <;>
      simp [graph,completeBipartiteGraph_adj] at he ⊢

/-- Sum over the three-by-three array of cross edges. -/
theorem cut_array (x : Vertex → Bool) :
    cut graph.edgeFinset x =
      ∑ i : Fin 3, ∑ j : Fin 3, if x (.inl i) = x (.inr j) then 0 else 1 := by
  let f (p : Fin 3 × Fin 3) : Sym2 Vertex := s(.inl p.1,.inr p.2)
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [f]
  have he : graph.edgeFinset = Finset.univ.image f := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      cases a <;> cases b <;> simp [f,graph,completeBipartiteGraph_adj,Prod.exists]
  rw [cut,he,Finset.sum_image hi.injOn,Fintype.sum_prod_type]
  simp only [f,cut_indicator]

/-- A bipartition cuts all nine edges, and no assignment cuts more. -/
theorem optimum : IsGreatest (Set.range (cut graph.edgeFinset)) 9 := by
  refine ⟨⟨Sum.elim (fun _ => false) (fun _ => true),?_⟩,?_⟩
  · norm_num [cut_array,Fin.sum_univ_three]
  rintro _ ⟨x,rfl⟩
  have h := cut_bound x regular
  rw [Fintype.card_sum,Fintype.card_fin] at h
  have hs : (0:ℝ) ≤ S graph := Nat.cast_nonneg _
  have ht : (0:ℝ) ≤ T graph := Nat.cast_nonneg _
  have hk : (0:ℝ) ≤ K graph := Nat.cast_nonneg _
  linarith only [h,hs,ht,hk]

/-- The printed threshold on this graph is equivalent to a cut of
at least seven edges. -/
theorem threshold (x : Vertex → Bool) :
    0.6924 * 9 ≤ cut graph.edgeFinset x ↔ 7 ≤ cut graph.edgeFinset x := by
  let n := ∑ i : Fin 3, ∑ j : Fin 3, if x (.inl i) = x (.inr j) then (0:ℕ) else 1
  have hn : cut graph.edgeFinset x = (n:ℝ) := by
    simp [n,cut_array]
  rw [hn]
  constructor
  · intro h
    have hh : (6:ℝ) < n := by linarith
    have hh' : 6 < n := by exact_mod_cast hh
    exact_mod_cast (show 7 ≤ n by omega)
  · exact fun h => (by norm_num : (0.6924:ℝ)*9 ≤ 7).trans h

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic.K33
