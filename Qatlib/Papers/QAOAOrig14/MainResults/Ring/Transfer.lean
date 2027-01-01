/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Local
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Outside
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Frustration

@[expose] public section

/-!
# Transferring a signed ring expectation to the open path

When the cycle has at least 2p+2 vertices, the root cone has
only 2p+1 edges. Move the reversed edge to one of the omitted
positions, then remove its effect on the measured root.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signed

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {n p : ℕ} (hn : 2*p+2 ≤ n+3)
include hn

/-- For each measured edge, at least one original edge is absent
from the finite-depth cone. -/
theorem outside_exists (i : Fin (n+3)) :
    ∃ d : Fin (n+3), s(d,d+1) ∉ treeEdges (cycleGraph (n+3)) p i (i+1) := by
  obtain ⟨hc,hd⟩ := connected_regular n
  have ha : (cycleGraph (n+3)).Adj i (i+1) := adj_iff.mpr (Or.inr rfl)
  have hs : 2*p+2 ≤ Fintype.card (Fin (n+3)) := by simpa using hn
  have hcount := treeEdges_card (no_collision hd hc hs) ha
  rw [(path_size hd hc hs ha).1] at hcount
  by_contra! h
  have hsub : (cycleGraph (n+3)).edgeFinset ⊆ treeEdges (cycleGraph (n+3)) p i (i+1) := by
    intro e he
    obtain ⟨d,hd⟩ := edge_surjective (n := n) ⟨e,he⟩
    have hh : s(d,d+1) = e := congrArg Subtype.val hd
    exact hh ▸ h d
  have hl := Finset.card_le_card hsub
  rw [card_edges] at hl
  omega

/-- In the auxiliary signed circuit each individual payoff has
exactly the original path expectation. -/
theorem signed_edge (β γ : Fin p → ℝ) (i : Fin (n+3)) :
    observe (cost (Fin.last (n+2))) β γ (reward (Fin.last (n+2)) i) = pathValue β γ := by
  obtain ⟨d,ho⟩ := outside_exists hn i
  obtain ⟨hc,hd⟩ := connected_regular n
  have ha : (cycleGraph (n+3)).Adj i (i+1) := adj_iff.mpr (Or.inr rfl)
  have hb : (cycleGraph (n+3)).Adj d (d+1) := adj_iff.mpr (Or.inr rfl)
  have hs : 2*p+2 ≤ Fintype.card (Fin (n+3)) := by simpa using hn
  have hi : i ≠ d := by
    rintro rfl
    exact ho (Finset.mem_insert_self _ _)
  have he : reward d i = fun x => (1 - parity x s(i,i+1))/2 :=
    funext fun _ => ite_eq_right hi
  rw [move_observe d i β γ,he,observe_cut,cost_eq,outside_parity ha hb β γ ho]
  exact common_edge hd hc hs β γ ha

/-- Summing over the signed ring realizes N copies of the same
path function with exactly the same angle vectors. -/
theorem signed_mean (β γ : Fin p → ℝ) :
    let C := cost (Fin.last (n+2))
    observe C β γ C = ((n+3:ℕ):ℝ) * pathValue β γ := by
  intro C
  have he : observe C β γ C = ∑ i, observe C β γ (reward (Fin.last (n+2)) i) := by
    change (∑ x, probability β γ C x * ∑ i, reward (Fin.last (n+2)) i x) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  rw [he]
  unfold C
  simp only [signed_edge hn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signed
