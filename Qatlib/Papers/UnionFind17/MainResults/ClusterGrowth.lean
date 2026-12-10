/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnionFind17.MainResults.ErasureParity

@[expose] public section

/-!
# Syndrome validation by growth of odd clusters

[UnionFind17], Algorithm 1, grows the boundary of each odd cluster.
An active edge joins vertices already in the same cluster. A growth round
activates the unused edges from odd clusters to other clusters. On the
subdivision of the physical graph, each such activation is one half-edge.
The bound below counts these rounds using the hidden error only as a proof
invariant. The growth operation itself uses the observed syndrome.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

variable {V E : Type*}

/-- An active edge joins vertices in the same component. -/
theorem endpoints_reachable (g : ErasedEdges V E) (active : Finset E) (e : E)
    (he : e ∈ active) : (g.activeGraph active).Reachable (g.left e) (g.right e) := by
  by_cases heq : g.left e = g.right e
  · rw [heq]
  · apply SimpleGraph.Adj.reachable
    exact ⟨heq, Or.inl ⟨e, he, rfl, rfl⟩⟩

variable [Fintype V]

/-- The vertices in the active connected component of a vertex. -/
noncomputable def cluster (g : ErasedEdges V E) (active : Finset E) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => (g.activeGraph active).Reachable v w

/-- Cluster membership is reachability in the current active graph. -/
theorem mem_cluster {g : ErasedEdges V E} {active : Finset E} {v w : V} :
    w ∈ g.cluster active v ↔ (g.activeGraph active).Reachable v w := by
  classical
  simp [cluster]

/-- Two vertices joined by active edges have the same cluster. -/
theorem cluster_eq_of_reachable {g : ErasedEdges V E} {active : Finset E} {u v : V}
    (h : (g.activeGraph active).Reachable u v) :
    g.cluster active u = g.cluster active v := by
  ext w
  simp only [mem_cluster]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- The parity of the observed syndrome inside a cluster. -/
noncomputable def clusterParity (g : ErasedEdges V E) (active : Finset E)
    (observed : V → ZMod 2) (v : V) : ZMod 2 :=
  ∑ w ∈ g.cluster active v, observed w

variable [Fintype E] [DecidableEq E]

/-- Add every edge crossing the boundary of at least one currently odd cluster. -/
noncomputable def grow (g : ErasedEdges V E) (observed : V → ZMod 2)
    (active : Finset E) : Finset E := by
  classical
  exact active ∪ Finset.univ.filter fun e =>
    ¬ (g.activeGraph active).Reachable (g.left e) (g.right e) ∧
      (g.clusterParity active observed (g.left e) ≠ 0 ∨
        g.clusterParity active observed (g.right e) ≠ 0)

/-- Growing the clusters preserves all previously active edges. -/
theorem subset_grow (g : ErasedEdges V E) (observed : V → ZMod 2) (active : Finset E) :
    active ⊆ g.grow observed active := by
  classical
  unfold grow
  exact Finset.subset_union_left

/-- If all clusters have zero parity, a growth round leaves the edges unchanged. -/
theorem grow_eq_of_even (g : ErasedEdges V E) (observed : V → ZMod 2) (active : Finset E)
    (heven : ∀ v, g.clusterParity active observed v = 0) :
    g.grow observed active = active := by
  classical
  ext e
  simp [grow, heven]

variable [DecidableEq V]

/-- An odd cluster grows at least one previously inactive edge of the actual error. -/
theorem odd_cluster_activates_error (g : ErasedEdges V E) (x : E → ZMod 2)
    (active : Finset E) (v : V) (hodd : g.clusterParity active (g.boundary x) v ≠ 0) :
    ∃ e, e ∉ active ∧ e ∈ g.grow (g.boundary x) active ∧ x e ≠ 0 := by
  classical
  obtain ⟨e, hcross, hx⟩ := g.exists_flipped_crossing x (g.cluster active v) hodd
  have hsep : ¬ (g.activeGraph active).Reachable (g.left e) (g.right e) := by
    intro h
    apply hcross
    simp only [mem_cluster]
    exact ⟨fun hl => hl.trans h, fun hr => hr.trans h.symm⟩
  have hparity :
      g.clusterParity active (g.boundary x) (g.left e) ≠ 0 ∨
        g.clusterParity active (g.boundary x) (g.right e) ≠ 0 := by
    by_cases hl : g.left e ∈ g.cluster active v
    · left
      have hsame := cluster_eq_of_reachable (mem_cluster.mp hl)
      simpa only [clusterParity, ← hsame] using hodd
    · right
      have hr : g.right e ∈ g.cluster active v := by
        by_contra hnot
        exact hcross ⟨fun h => False.elim (hl h), fun h => False.elim (hnot h)⟩
      have hsame := cluster_eq_of_reachable (mem_cluster.mp hr)
      simpa only [clusterParity, ← hsame] using hodd
  refine ⟨e, fun he => hsep (g.endpoints_reachable active e he), ?_, hx⟩
  simp only [grow, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨hsep, hparity⟩

/-- The erroneous edges still available to be consumed by growth. -/
def uncoveredErrors (x : E → ZMod 2) (active : Finset E) : Finset E :=
  Finset.univ.filter fun e => x e ≠ 0 ∧ e ∉ active

/-- The number of unactivated erroneous edges strictly decreases in each odd round. -/
theorem uncovered_errors_card_decreases (g : ErasedEdges V E) (x : E → ZMod 2)
    (active : Finset E) (v : V) (hodd : g.clusterParity active (g.boundary x) v ≠ 0) :
    (uncoveredErrors x (g.grow (g.boundary x) active)).card < (uncoveredErrors x active).card := by
  obtain ⟨e, hbefore, hafter, herr⟩ := g.odd_cluster_activates_error x active v hodd
  have hsubset : uncoveredErrors x (g.grow (g.boundary x) active) ⊆ uncoveredErrors x active := by
    intro f hf
    simp only [uncoveredErrors, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact ⟨hf.1, fun hact => hf.2 (g.subset_grow _ _ hact)⟩
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, fun heq => ?_⟩
  have hmem : e ∈ uncoveredErrors x active := by
    simp [uncoveredErrors, herr, hbefore]
  rw [← heq] at hmem
  simp [uncoveredErrors, hafter] at hmem

omit [DecidableEq V] in
/-- Perform the specified number of simultaneous boundary-growth rounds. -/
noncomputable def growRounds (g : ErasedEdges V E) (observed : V → ZMod 2) :
    ℕ → Finset E → Finset E
  | 0, active => active
  | n + 1, active => growRounds g observed n (g.grow observed active)

omit [DecidableEq V] in
/-- A sequence of growth rounds can be split into an initial and a remaining run. -/
theorem grow_rounds_add (g : ErasedEdges V E) (observed : V → ZMod 2)
    (m n : ℕ) (active : Finset E) :
    g.growRounds observed (m + n) active =
      g.growRounds observed n (g.growRounds observed m active) := by
  induction m generalizing active with
  | zero => simp only [Nat.zero_add, growRounds]
  | succ m ih => simp only [Nat.succ_add, growRounds, ih]

omit [DecidableEq V] in
/-- A state with even clusters is fixed by any remaining rounds. -/
theorem grow_rounds_eq_of_even (g : ErasedEdges V E) (observed : V → ZMod 2)
    (active : Finset E) (heven : ∀ v, g.clusterParity active observed v = 0) (n : ℕ) :
    g.growRounds observed n active = active := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [growRounds, g.grow_eq_of_even observed active heven] using ih

/-- Growth validates every cluster once the number of rounds reaches the number
of initially inactive erroneous edges in the growth graph. -/
theorem even_clusters_after_growth (g : ErasedEdges V E) (x : E → ZMod 2)
    (active : Finset E) (n : ℕ) (hbudget : (uncoveredErrors x active).card ≤ n) :
    ∀ v, g.clusterParity (g.growRounds (g.boundary x) n active) (g.boundary x) v = 0 := by
  classical
  induction n generalizing active with
  | zero =>
    intro v
    change g.clusterParity active (g.boundary x) v = 0
    by_contra hodd
    have hlt := g.uncovered_errors_card_decreases x active v hodd
    omega
  | succ n ih =>
    by_cases heven : ∀ v, g.clusterParity active (g.boundary x) v = 0
    · rwa [g.grow_rounds_eq_of_even _ _ heven]
    · obtain ⟨v, hodd⟩ := not_forall.mp heven
      have hlt := g.uncovered_errors_card_decreases x active v hodd
      exact ih (g.grow (g.boundary x) active) (by omega)

end Qatlib.Papers.UnionFind17.MainResults.ErasedEdges
