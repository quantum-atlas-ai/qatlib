/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Cut
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Induced
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Optimum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact maximum cut of the example family

For an odd number of cells the two tracks carry vertex-disjoint
odd cycles. Each forces a different missed edge. Together with
the explicit coloring this shows the deficit is exactly two.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

open SimpleGraph Graph Optimization
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Definitions

variable {m : ℕ}

private def swapTrack (x : Vertex m) : Vertex m := (x.1,!x.2.1,x.2.2)

private theorem swap_adj {x y : Vertex m} (h : (graph m).Adj x y) :
    (graph m).Adj (swapTrack x) (swapTrack y) := by
  obtain ⟨d,rfl⟩ := h
  refine ⟨d,?_⟩
  fin_cases d
  · rfl
  · rfl
  · rcases x with ⟨j,b,i⟩
    by_cases hi : i = 0 <;> simp [swapTrack,neighbor,mate,hi]

private theorem missed_track (ho : Odd (m+1)) (x : Vertex m → Bool) (b : Bool) :
    ∃ u v, s(u,v) ∈ missed x ∧ u.2.1 = b ∧ v.2.1 = b := by
  let e := induced (m := m) (fun _ => false)
  let f (i) := if b then swapTrack (e i) else e i
  have ht (i) : (f i).2.1 = b := by cases b <;> rfl
  have hl : Odd (7*m+7) := by
    rw [show 7*m+7 = 7*(m+1) by ring]
    exact Odd.mul (by decide : Odd 7) ho
  obtain ⟨i,hi⟩ := Ring.odd_obstruction (n := 7*m+4) hl (x ∘ f)
  have ha : (graph m).Adj (e i) (e (i+1)) :=
    e.map_rel_iff.mpr ((Ring.adj_iff (n := 7*m+4)).mpr (Or.inr rfl))
  have hb : (graph m).Adj (f i) (f (i+1)) := by
    unfold f
    split
    · exact swap_adj ha
    · exact ha
  refine ⟨f i,f (i+1),Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hb,?_⟩,ht _,ht _⟩
  simp only [Function.comp_apply] at hi
  rw [parity_mk,sgn,ite_eq_left hi]

/-- At least two distinct edges are missed by any cut. -/
theorem two_missed (ho : Odd (m+1)) (x : Vertex m → Bool) : 2 ≤ (missed x).card := by
  obtain ⟨u,v,h₁,hu,_⟩ := missed_track ho x false
  obtain ⟨a,b,h₂,ha,hb⟩ := missed_track ho x true
  have hne : s(u,v) ≠ s(a,b) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,_⟩
    · rw [h,ha] at hu
      contradiction
    · rw [h,hb] at hu
      contradiction
  simpa [hne] using Finset.card_le_card (show {s(u,v),s(a,b)} ⊆ missed x from
    Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr h₂))

/-- Number of edges, without double counting either orientation. -/
theorem edge_total (m : ℕ) : (graph m).edgeFinset.card = 45*(m+1) := by
  have he := Cubic.edge_number (regular m)
  rw [order] at he
  omega

/-- Exactly two missed edges characterize the optimal cut. -/
theorem best_exact (ho : Odd (m+1)) :
    best (instanceOf (graph m)) = ((graph m).edgeFinset.card : ℝ) - 2 := by
  apply le_antisymm _ (best_lower m)
  obtain ⟨x,hx⟩ := (best_cut (G := graph m)).1
  have he : (2:ℝ) ≤ (missed x).card := by exact_mod_cast two_missed ho x
  linarith only [he,hx,accounting x]

/-- These graphs are not bipartite. -/
theorem not_bipartite (ho : Odd (m+1)) : ¬(graph m).IsBipartite := by
  intro h
  linarith only [best_exact ho,bipartite_cut h]

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
