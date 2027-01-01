/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Volumes
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Counting vertices in a rooted incidence ball

A connected family of s clauses has at most 1+ks vertices. Attaining
that bound at each layer is exactly what the contraction needs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular

variable {V E : Type} [DecidableEq V] [DecidableEq E] {k : ℕ}

/-- In a union attaining the sum of uniform cardinality bounds, each
individual set is full and disjoint from all the others. -/
theorem tight_union (S : Finset E) (C : E → Finset V)
    (hc : ∀ e ∈ S, (C e).card ≤ k) (ht : S.card * k ≤ (S.biUnion C).card)
    {e : E} (he : e ∈ S) :
    (C e).card = k ∧ Disjoint (C e) ((S.erase e).biUnion C) := by
  let U := (S.erase e).biUnion C
  have hu : U.card ≤ (S.erase e).card * k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun i hi => hc i (Finset.mem_erase.mp hi).2
  have hs := Finset.card_union_add_card_inter (C e) U
  have hU : C e ∪ U = S.biUnion C := by
    rw [← Finset.insert_erase he,Finset.biUnion_insert]
  rw [hU] at hs
  have hd : S.card * k = (S.erase e).card * k + k := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Finset.card_erase_add_one he]
  have hh := hc e he
  have hz : (C e ∩ U).card = 0 := by omega
  exact ⟨by omega,Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)⟩

variable [Fintype E] {H : E → Finset V} (r : E) (hu : uniform H k)
include hu

/-- Each new edge meets the old ball and thus adds at most k sites. -/
theorem child_bound (t : ℕ) (e : E) (he : e ∈ branches H r t) :
    (children H r t e).card ≤ k := by
  obtain ⟨v,hv,hve⟩ := (mem_next H r).mp (Finset.mem_sdiff.mp he).1
  have hs : children H r t e ⊆ (H e).erase v := by
    intro w hw
    obtain ⟨hw',hn⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hv),hw'⟩
  exact (Finset.card_le_card hs).trans (by rw [Finset.card_erase_of_mem hve,hu e];omega)

/-- Cardinality accounting at every radius. -/
theorem ball_bound (t : ℕ) :
    (vertices H r t).card ≤ (edges H r t).card * k + 1 := by
  induction t with
  | zero => simp [root_vertices,edges,hu r]
  | succ t ih =>
    have h : (front H r (t+1)).card ≤ (branches H r t).card * k := by
      rw [children_union]
      exact Finset.card_biUnion_le_card_mul _ _ _ (child_bound r hu t)
    have hv : (front H r (t+1)).card + (vertices H r t).card =
        (vertices H r (t+1)).card :=
      Finset.card_sdiff_add_card_eq_card (vertices_mono _ _ _)
    have he : (branches H r t).card + (edges H r t).card =
        (edges H r (t+1)).card :=
      Finset.card_sdiff_add_card_eq_card (edges_mono _ _ hu _)
    rw [← he,add_mul]
    omega

/-- A maximal next ball requires a full disjoint set of k children
for every edge in the new layer. -/
theorem full_children {t : ℕ}
    (h : (edges H r (t+1)).card * k < (vertices H r (t+1)).card)
    {e : E} (he : e ∈ branches H r t) :
    (children H r t e).card = k ∧
    Disjoint (children H r t e) (((branches H r t).erase e).biUnion (children H r t)) := by
  apply tight_union _ _ (child_bound r hu t) _ he
  rw [← children_union]
  have hv : (front H r (t+1)).card + (vertices H r t).card =
      (vertices H r (t+1)).card :=
    Finset.card_sdiff_add_card_eq_card (vertices_mono _ _ _)
  have hb : (branches H r t).card + (edges H r t).card =
      (edges H r (t+1)).card :=
    Finset.card_sdiff_add_card_eq_card (edges_mono _ _ hu _)
  rw [← hb,add_mul] at h
  have := ball_bound r hu t
  omega

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
