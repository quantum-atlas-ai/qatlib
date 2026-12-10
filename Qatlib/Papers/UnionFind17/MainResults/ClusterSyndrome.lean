/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnionFind17.MainResults.ClusterGrowth

@[expose] public section

/-!
# Realizing all even cluster syndromes

[UnionFind17], Lemma 1 and Algorithm 1, validate every cluster before
seeking a correction supported on the grown edges. A path from each occupied
syndrome vertex to its cluster root realizes the vertex bit and a root bit.
Summing the paths cancels the root bits exactly when each cluster has even parity.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

variable {V E : Type*}

/-- Choose a vertex of a nonempty finite set, with an unused fallback on the empty set. -/
private noncomputable def chooseRoot (fallback : V) (s : Finset V) : V := by
  classical
  exact if h : s.Nonempty then h.choose else fallback

/-- The chosen root of a nonempty finite set belongs to that set. -/
private theorem choose_root_mem (fallback : V) {s : Finset V} (h : s.Nonempty) :
    chooseRoot fallback s ∈ s := by
  rw [chooseRoot, dite_eq_left h]
  exact h.choose_spec

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- If every active component has even syndrome parity, a single correction
chain realizes the whole syndrome and is supported on the active edges. -/
theorem exists_correction_on_even_clusters (g : ErasedEdges V E) (active : Finset E)
    (observed : V → ZMod 2) (heven : ∀ v, g.clusterParity active observed v = 0) :
    ∃ x : E → ZMod 2, (∀ e ∉ active, x e = 0) ∧ g.boundary x = observed := by
  classical
  rcases isEmpty_or_nonempty V with hv | hv
  · exact ⟨0, fun _ _ => rfl, funext fun v => (hv.false v).elim⟩
  obtain ⟨fallback⟩ := hv
  let root (v : V) := chooseRoot fallback (g.cluster active v)
  have root_mem (v : V) : root v ∈ g.cluster active v :=
    choose_root_mem fallback ⟨v, mem_cluster.mpr SimpleGraph.Reachable.rfl⟩
  have same_root (u v : V) : root u = root v ↔ v ∈ g.cluster active u := by
    constructor
    · intro h
      have hu := mem_cluster.mp (root_mem u)
      rw [h] at hu
      exact mem_cluster.mpr (hu.trans (mem_cluster.mp (root_mem v)).symm)
    · intro h
      unfold root
      rw [cluster_eq_of_reachable (mem_cluster.mp h)]
  have reach_root (v : V) : ∃ x : E → ZMod 2, (∀ e ∉ active, x e = 0) ∧
      g.boundary x = vertexBit (root v) + vertexBit v :=
    g.walk_has_supported_boundary active (mem_cluster.mp (root_mem v)).symm.some
  choose x support_x boundary_x using reach_root
  refine ⟨∑ w, observed w • x w, ?_, ?_⟩
  · intro e he
    simp [Finset.sum_apply, support_x _ e he]
  · rw [map_sum]
    simp_rw [map_smul, boundary_x, smul_add, Finset.sum_add_distrib]
    have source_bits : (∑ w, observed w • vertexBit w) = observed := by
      funext v
      simp [Finset.sum_apply, vertexBit, Pi.single_apply, mul_ite, Finset.sum_ite_eq]
    have root_bits : (∑ w, observed w • vertexBit (root w)) = 0 := by
      funext v
      let fibre : Finset V := Finset.univ.filter fun w => root w = v
      have hsum : ∑ w ∈ fibre, observed w = 0 := by
        by_cases h : ∃ w, root w = v
        · obtain ⟨w, hw⟩ := h
          have heq : fibre = g.cluster active w := by
            ext u
            simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and, ← hw]
            exact ⟨fun a => (same_root w u).mp a.symm, fun a => ((same_root w u).mpr a).symm⟩
          rw [heq]
          exact heven w
        · have heq : fibre = ∅ := by
            ext w
            simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            exact fun hw => h ⟨w, hw⟩
          simp [heq]
      simpa [fibre, Finset.sum_filter, Finset.sum_apply, vertexBit, Pi.single_apply, mul_ite,
        eq_comm] using hsum
    rw [root_bits, source_bits, zero_add]

end Qatlib.Papers.UnionFind17.MainResults.ErasedEdges
