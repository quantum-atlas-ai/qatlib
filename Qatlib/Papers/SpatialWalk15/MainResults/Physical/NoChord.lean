/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RootLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A deletion test for the local tree structure

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}


/-- The graph with one specified pair removed. -/
def erase (G : SimpleGraph V) (v w : V) := G.deleteEdges {s(v,w)}

/-- An edge with both ends still reachable after its deletion. -/
def chord (G : SimpleGraph V) (i : V) (R : ℕ) :=
  ∃ v w, G.Adj v w ∧ reaches (erase G v w) i R v ∧ reaches (erase G v w) i R w

/-- No such edge in the stated neighborhood. This condition can be
tested by exposing every edge from an independent erased graph. -/
def LocalTree (G : SimpleGraph V) (i : V) (R : ℕ) := ¬ chord G i R

omit [Fintype V] [DecidableEq V] in
/-- Adjacency in the graph with a single edge removed. -/
theorem erase_adj : (erase G v w).Adj u z ↔ G.Adj u z ∧ s(u,z) ≠ s(v,w) := by
  rw [erase,deleteEdges_adj,Set.mem_singleton_iff]

omit [Fintype V] [DecidableEq V] in
/-- If the deleted edge has an endpoint outside the current ball,
all paths witnessing membership in this ball remain available. -/
theorem erase_preserves (w : V) (hv : ¬ reaches G i r v) (hu : reaches G i r u) :
    reaches (erase G v w) i r u := by
  induction r generalizing u with
  | zero => exact hu
  | succ r ih =>
    have ha : ¬ reaches G i r v := fun h => hv (further h (by omega))
    have hb : u ≠ v := fun h => hv (h ▸ hu)
    rw [reaches] at hu
    rcases hu with h|⟨z,hz,he⟩
    · exact further (ih ha h) (by omega)
    apply step (ih ha hz)
    refine erase_adj.mpr ⟨he,?_⟩
    intro h
    exact (Sym2.eq_iff.mp h).elim (fun e => ha (e.1 ▸ hz)) (fun e => hb e.2)

omit [DecidableEq V] in
/-- For a newly reached vertex with two previously reached neighbors,
one of those incident edges would be a chord. -/
theorem LocalTree.unique (h : LocalTree G i R) (hr : r+1 ≤ R)
    (hv : v ∈ layer G i (r+1)) (hw : reaches G i r w) (hu : reaches G i r u)
    (hew : G.Adj v w) (heu : G.Adj v u) : w = u := by
  by_contra hne
  have hx := (in_next.mp hv).2
  have he : (erase G v w).Adj u v := by
    refine erase_adj.mpr ⟨heu.symm,?_⟩
    intro hc
    exact (Sym2.eq_iff.mp hc).elim (fun e => heu.ne.symm e.1) (fun e => hne e.1.symm)
  exact h ⟨v,w,hew,further (step (erase_preserves w hx hu) he) hr,
    further (erase_preserves w hx hw) (by omega)⟩

omit [DecidableEq V] in
/-- Both endpoints of a same-layer edge have paths through earlier
layers that avoid that edge. -/
theorem same_arrival (hv : v ∈ layer G i r) (hw : w ∈ layer G i r) :
    reaches (erase G v w) i r v := by
  cases r with
  | zero => exact (in_layer.mp hv).1
  | succ n =>
    obtain ⟨z,hz,he⟩ := predecessor hv
    have hz' := (in_layer.mp hz).1
    apply step (erase_preserves w (in_next.mp hv).2 hz')
    refine erase_adj.mpr ⟨he,?_⟩
    intro hc
    exact (Sym2.eq_iff.mp hc).elim (fun e => he.ne e.1)
      (fun e => (in_next.mp hw).2 (e.1 ▸ hz'))

omit [DecidableEq V] in
/-- Under the deletion test, no edge joins two sites in the same layer. -/
theorem LocalTree.no_horizontal (h : LocalTree G i R) (hr : r ≤ R)
    (hv : v ∈ layer G i r) (hw : w ∈ layer G i r) : ¬ G.Adj v w := by
  intro he
  have hu := same_arrival hw hv
  rw [erase,Sym2.eq_swap] at hu
  exact h ⟨v,w,he,further (same_arrival hv hw) hr,further hu hr⟩

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
