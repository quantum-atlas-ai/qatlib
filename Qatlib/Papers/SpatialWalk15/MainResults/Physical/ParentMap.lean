/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NoChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summing a rooted layer by parents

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


/-- Parent on a shortest path. Its value outside the next layer is
irrelevant. On the local tree the choice is unique. -/
def parent (G : SimpleGraph V) (i : V) (r : ℕ) (w : V) : V :=
  if h : w ∈ layer G i (r+1) then (predecessor h).choose else i

/-- Children reached from a vertex in layer r. -/
def children (G : SimpleGraph V) (i : V) (r : ℕ) (v : V) :=
  (layer G i (r+1)).filter (G.Adj v)

omit [DecidableEq V] in
/-- Child membership uses only the next layer and adjacency. -/
theorem child_iff : w ∈ children G i r v ↔ w ∈ layer G i (r+1) ∧ G.Adj v w :=
  Finset.mem_filter

/-- Parent membership and adjacency. -/
theorem parent_spec (hw : w ∈ layer G i (r+1)) :
    parent G i r w ∈ layer G i r ∧ G.Adj (parent G i r w) w := by
  rw [parent,dite_eq_left hw]
  exact (predecessor hw).choose_spec

/-- In a tree the reverse incidence relation is a function. -/
theorem LocalTree.parent_iff (h : LocalTree G i R) (hr : r+1 ≤ R)
    (hv : v ∈ layer G i r) (hw : w ∈ layer G i (r+1)) :
    G.Adj v w ↔ v = parent G i r w := by
  obtain ⟨hu,he⟩ := parent_spec hw
  exact ⟨fun hf => h.unique hr hw (in_layer.mp hv).1 (in_layer.mp hu).1 hf.symm he.symm,
    fun e => e.symm ▸ he⟩

omit [DecidableEq V] in
/-- The root has no parent, so all its neighbors are children. -/
theorem root_children (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    children G i 0 i = G.neighborFinset i := by
  ext j
  rw [child_iff,mem_neighborFinset]
  refine ⟨And.right,fun he => ⟨in_next.mpr ⟨?_,?_⟩,he⟩⟩
  · exact step (r := 0) rfl he
  exact he.ne.symm

/-- Except for the unique parent, all the neighbors of a nonroot
point are in the next layer. -/
theorem LocalTree.children_eq [DecidableRel G.Adj] (h : LocalTree G i R)
    (hr : r+1 ≤ R) (hv : v ∈ layer G i (r+1)) :
    children G i (r+1) v = (G.neighborFinset v).erase (parent G i r v) := by
  obtain ⟨hp,he⟩ := parent_spec hv
  ext w
  rw [child_iff,Finset.mem_erase,mem_neighborFinset]
  refine ⟨fun hw => ⟨?_,hw.2⟩,fun hw => ⟨?_,hw.2⟩⟩
  · intro ht
    exact (in_layer.mp hw.1).2 r (by omega) (ht.symm ▸ (in_layer.mp hp).1)
  refine in_next.mpr ⟨step (in_layer.mp hv).1 hw.2,?_⟩
  intro ha
  have hb : ¬ reaches G i r w := fun hc =>
    hw.1 (h.unique hr hv hc (in_layer.mp hp).1 hw.2 he.symm)
  exact h.no_horizontal hr hv (in_next.mpr ⟨ha,hb⟩) hw.2

/-- Double sums over adjacent layers can be evaluated either by
children or by their unique parents. -/
theorem LocalTree.fibers {M : Type*} [AddCommMonoid M] (h : LocalTree G i R)
    (hr : r+1 ≤ R) (f : V → V → M) :
    ∑ v ∈ layer G i r, ∑ w ∈ children G i r v, f v w =
      ∑ w ∈ layer G i (r+1), f (parent G i r w) w := by
  simp only [children,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_eq_single_of_mem (parent G i r w) (parent_spec hw).1]
  · rw [ite_eq_left (parent_spec hw).2]
  intro v hv he
  exact ite_eq_right fun ha => he ((h.parent_iff hr hv hw).mp ha)

omit [DecidableEq V] in
/-- A sum of child values counts the next layer exactly once. -/
theorem LocalTree.reindex {M : Type*} [AddCommMonoid M] (h : LocalTree G i R)
    (hr : r+1 ≤ R) (f : V → M) :
    ∑ v ∈ layer G i r, ∑ w ∈ children G i r v, f w = ∑ w ∈ layer G i (r+1), f w := by
  classical
  exact h.fibers hr (fun _ w => f w)

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
