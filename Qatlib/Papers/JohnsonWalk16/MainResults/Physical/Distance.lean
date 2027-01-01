/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Relabel
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distances and diameter for arbitrary marked subsets

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
variable {n k d : ℕ} {u v w : JohnsonVertex n k}

open JohnsonBridge

/-- The exchange count never exceeds the number of points in the subset. -/
theorem distance_le (v w : JohnsonVertex n k) : exchangeDistance v w ≤ k :=
  (Finset.card_le_card (Finset.sdiff_subset : v.val \ w.val ⊆ v.val)).trans_eq v.property

/-- Adjacent and nonadjacent pairs both admit walks of the stated length.
Transporting a shortest walk back proves optimality. -/
theorem distance (v w : JohnsonVertex n k) :
    (johnsonGraph n k).Reachable v w ∧ (johnsonGraph n k).dist v w = exchangeDistance v w := by
  obtain ⟨x,rfl⟩ := (move w).surjective v
  rw [move_layer]
  let e := pointed w
  have me : e (marked n k) = w := move_marked w
  have h : (johnsonGraph n k).Reachable (e x) (e (marked n k)) ∧
      (johnsonGraph n k).dist (e x) (e (marked n k)) = distanceLayer x := by
    obtain ⟨p,hp⟩ := exists_walk_to_marked x
    have conn : (johnsonGraph n k).Reachable (e x) (e (marked n k)) := ⟨p.map e.toHom⟩
    refine ⟨conn,le_antisymm ?_ ?_⟩
    · exact (SimpleGraph.dist_le (p.map e.toHom)).trans_eq
        ((SimpleGraph.Walk.length_map e.toHom p).trans hp)
    · obtain ⟨q,hq⟩ := conn.exists_walk_length_eq_dist
      have lo := (SimpleGraph.dist_le (q.map e.symm.toHom)).trans_eq
        ((SimpleGraph.Walk.length_map e.symm.toHom q).trans hq)
      change (graph n k).dist (e.symm (e x)) (e.symm (e (marked n k))) ≤ _ at lo
      rw [show e.symm (e x) = x from (move w).symm_apply_apply x,
        show e.symm (e (marked n k)) = _ from (move w).symm_apply_apply (marked n k),
        distance_eq_layer] at lo
      exact lo
  rw [me] at h
  exact h

/-- The graph is connected as long as the ground set admits such a vertex. -/
theorem connected (hk : k ≤ n) : (johnsonGraph n k).Connected := by
  have h : 0 < Fintype.card (JohnsonVertex n k) := by
    rw [card_johnsonVertex]
    exact Nat.choose_pos hk
  let _ := Fintype.card_pos_iff.mp h
  exact ⟨fun u v => (distance u v).1⟩

/-- Every mark has vertices in the outermost shell if there are enough fresh symbols. -/
theorem farthest (hn : 2*k ≤ n) (w : JohnsonVertex n k) :
    ∃ v : JohnsonVertex n k, (johnsonGraph n k).dist v w = k := by
  obtain ⟨⟨v,hv⟩⟩ := Fintype.card_pos_iff.mp (shellCount_pos w k le_rfl (by omega))
  exact ⟨v,(distance v w).2.trans hv⟩

/-- In particular the tetrahedral graph has diameter three as soon as n is at least six. -/
theorem diameter (hn : 2*k ≤ n) : (johnsonGraph n k).diam = k := by
  obtain ⟨w⟩ := (connected (k := k) (n := n) (by omega)).nonempty
  obtain ⟨v,h⟩ := farthest hn w
  have bound : (johnsonGraph n k).ediam = k := by
    apply le_antisymm
    · apply SimpleGraph.ediam_le_of_edist_le
      intro a b
      rw [← (distance a b).1.coe_dist_eq_edist,(distance a b).2]
      exact_mod_cast distance_le a b
    · have h1 := SimpleGraph.edist_le_ediam (G := johnsonGraph n k) (u := v) (v := w)
      rw [← (distance v w).1.coe_dist_eq_edist,h] at h1
      exact h1
  rw [SimpleGraph.diam,bound,ENat.toNat_natCast]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
