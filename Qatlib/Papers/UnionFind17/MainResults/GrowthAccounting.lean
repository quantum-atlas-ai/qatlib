/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnionFind17.MainResults.HalfEdgeGrowth

@[expose] public section

/-!
# Counting odd-component growth events

In Algorithm 1 of [UnionFind17], an odd connected component must
touch an erroneous edge crossing its boundary. Its activation can be
charged to the incidence on that component's side of the crossing
edge. Two different components cannot be charged to the same incidence.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]

/-- The distinct connected clusters with odd measured syndrome parity. -/
noncomputable def oddClusters (g : ErasedEdges V E) (observed : V → ZMod 2)
    (active : Finset E) : Finset (Finset V) :=
  (Finset.univ.image (g.cluster active)).filter fun C => ∑ v ∈ C, observed v ≠ 0

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] in
private def endAt (g : ErasedEdges V E) (a : E × Bool) : V :=
  if a.2 then g.left a.1 else g.right a.1

/-- A round activates at least one distinct error incidence per odd cluster. -/
theorem odd_clusters_charge (g : ErasedEdges V E) (x : E → ZMod 2) (active : Finset E) :
    (g.oddClusters (g.boundary x) active).card +
        2 * (uncoveredErrors x (g.grow (g.boundary x) active)).card ≤
      2 * (uncoveredErrors x active).card := by
  classical
  let grown := g.grow (g.boundary x) active
  let old := uncoveredErrors x active
  let new := uncoveredErrors x grown
  have hsub : new ⊆ old := by
    intro e he
    have h := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨h.1, h.2.1, fun ha => h.2.2 (g.subset_grow _ _ ha)⟩
  have hrepr (C : Finset V) (hC : C ∈ g.oddClusters (g.boundary x) active) :
      ∃ v : V, g.cluster active v = C := by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
    exact ⟨v, hv⟩
  have hwitness (C : Finset V) (hC : C ∈ g.oddClusters (g.boundary x) active) :
      ∃ a : E × Bool, g.endAt a ∈ C ∧ a.1 ∈ old \ new := by
    obtain ⟨v, hv⟩ := hrepr C hC
    have hodd : g.clusterParity active (g.boundary x) v ≠ 0 := by
      simpa only [clusterParity, hv] using (Finset.mem_filter.mp hC).2
    obtain ⟨e, hcross, herr⟩ := g.exists_flipped_crossing x C (Finset.mem_filter.mp hC).2
    have hsep : ¬ (g.activeGraph active).Reachable (g.left e) (g.right e) := by
      rw [← hv] at hcross
      intro h
      exact hcross ⟨fun hl => mem_cluster.mpr ((mem_cluster.mp hl).trans h),
        fun hr => mem_cluster.mpr ((mem_cluster.mp hr).trans h.symm)⟩
    have hbefore : e ∉ active := fun ha => hsep (g.endpoints_reachable active e ha)
    have hactive (u : V) (hu : u ∈ C) (hside : u = g.left e ∨ u = g.right e) :
        e ∈ old \ new := by
      have hreach : (g.activeGraph active).Reachable v u := mem_cluster.mp (hv ▸ hu)
      have huodd : g.clusterParity active (g.boundary x) u ≠ 0 := by
        simpa only [clusterParity, ← cluster_eq_of_reachable hreach] using hodd
      have hor : g.clusterParity active (g.boundary x) (g.left e) ≠ 0 ∨
          g.clusterParity active (g.boundary x) (g.right e) ≠ 0 := by
        rcases hside with h | h
        · exact Or.inl (h ▸ huodd)
        · exact Or.inr (h ▸ huodd)
      have hafter : e ∈ grown := by
        simp only [grown, grow, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨hsep, hor⟩
      simp [old, new, uncoveredErrors, herr, hbefore, hafter]
    by_cases hl : g.left e ∈ C
    · exact ⟨(e, true), by simpa [endAt] using hl, hactive _ hl (Or.inl rfl)⟩
    · have hr : g.right e ∈ C := by
        by_contra hnot
        exact hcross ⟨fun h => (hl h).elim, fun h => (hnot h).elim⟩
      exact ⟨(e, false), by simpa [endAt] using hr, hactive _ hr (Or.inr rfl)⟩
  let Cset := g.oddClusters (g.boundary x) active
  let chooseInc (C : Cset) : E × Bool := (hwitness C.val C.property).choose
  have hchoose (C : Cset) : g.endAt (chooseInc C) ∈ C.val ∧ (chooseInc C).1 ∈ old \ new :=
    (hwitness C.val C.property).choose_spec
  have hcard : Cset.card ≤ 2 * (old \ new).card := by
    have h := Finset.card_le_card_of_injOn
      (s := (Finset.univ : Finset Cset)) (t := (old \ new) ×ˢ Finset.univ) chooseInc
      (fun C _ => Finset.mem_product.mpr ⟨(hchoose C).2, Finset.mem_univ _⟩)
      (fun A _ B _ h => by
        apply Subtype.ext
        obtain ⟨v, hv⟩ := hrepr A.val A.property
        obtain ⟨u, hu⟩ := hrepr B.val B.property
        have ha : (g.activeGraph active).Reachable v (g.endAt (chooseInc A)) := by
          apply mem_cluster.mp
          rw [hv]
          exact (hchoose A).1
        have hb : (g.activeGraph active).Reachable u (g.endAt (chooseInc A)) := by
          apply mem_cluster.mp
          rw [hu, h]
          exact (hchoose B).1
        rw [← hv, ← hu]
        exact cluster_eq_of_reachable (ha.trans hb.symm))
    simpa [Finset.card_product, Nat.mul_comm] using h
  have hbalance := Finset.card_sdiff_add_card_eq_card hsub
  change Cset.card + 2 * new.card ≤ 2 * old.card
  omega

/-- Count the odd clusters processed over a prescribed run of actual growth rounds. -/
noncomputable def clusterActivationCount (g : ErasedEdges V E) (observed : V → ZMod 2) :
    ℕ → Finset E → ℕ
  | 0, _ => 0
  | n + 1, active => (g.oddClusters observed active).card +
      clusterActivationCount g observed n (g.grow observed active)

/-- The activation bound leaves credit for every erroneous edge that
is still inactive at the stopping time. -/
theorem cluster_activations_budget (g : ErasedEdges V E) (x : E → ZMod 2)
    (n : ℕ) (active : Finset E) :
    g.clusterActivationCount (g.boundary x) n active +
      2 * (uncoveredErrors x (g.growRounds (g.boundary x) n active)).card ≤
        2 * (uncoveredErrors x active).card := by
  induction n generalizing active with
  | zero => simp [clusterActivationCount, growRounds]
  | succ n ih =>
    have hnext := ih (g.grow (g.boundary x) active)
    have hnow := g.odd_clusters_charge x active
    simp only [clusterActivationCount, growRounds]
    omega

/-- In the half-edge graph used by Algorithm 1 the total number of
odd cluster activations is at most four per initially unerased error. -/
theorem half_edge_activations_budget (g : ErasedEdges V E) (x : E → ZMod 2)
    (n : ℕ) (erasure : Finset E) :
    g.subdivide.clusterActivationCount (liftSyndrome (g.boundary x)) n (liftErasure erasure) ≤
      4 * (uncoveredErrors x erasure).card := by
  have h := g.subdivide.cluster_activations_budget (liftWord x) n (liftErasure erasure)
  rw [g.boundary_lift_word, uncovered_lift_erasure,
    Finset.card_product, Finset.card_univ, Fintype.card_bool] at h
  omega

end Qatlib.Papers.UnionFind17.MainResults.ErasedEdges
