/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CommonEnergy
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Layering a neighborhood by first arrival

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


/-- Reachability in at most r steps from the specified root. -/
def reaches (G : SimpleGraph V) (i : V) : ℕ → V → Prop
  | 0, v => v = i
  | r+1, v => reaches G i r v ∨ ∃ w, reaches G i r w ∧ G.Adj w v

/-- The finite ball with a specified hop limit. -/
def ball (G : SimpleGraph V) (i : V) (r : ℕ) :=
  Finset.univ.filter (reaches G i r)

/-- First arrival at exactly r steps. -/
def layer (G : SimpleGraph V) (i : V) (r : ℕ) :=
  (ball G i r).filter (fun v => ∀ k < r, ¬ reaches G i k v)

omit [Fintype V] [DecidableEq V] in
/-- Increasing the hop limit can only add vertices. -/
theorem further (h : reaches G i r v) (hr : r ≤ n) : reaches G i n v := by
  induction n, hr using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => rw [reaches]; exact Or.inl ih

omit [Fintype V] [DecidableEq V] in
/-- One edge extends a path by one step. -/
theorem step (h : reaches G i r v) (he : G.Adj v w) : reaches G i (r+1) w := by
  rw [reaches]
  exact Or.inr ⟨v,h,he⟩

omit [DecidableEq V] in
/-- Membership in the finite neighborhood. -/
theorem in_ball : v ∈ ball G i r ↔ reaches G i r v := by simp [ball]

omit [DecidableEq V] in
/-- Membership in an exact layer. -/
theorem in_layer : v ∈ layer G i r ↔ reaches G i r v ∧ ∀ k < r, ¬ reaches G i k v := by
  rw [layer,Finset.mem_filter,in_ball]

omit [DecidableEq V] in
/-- The zeroth layer consists of the root. -/
theorem layer_zero (G : SimpleGraph V) (i : V) : layer G i 0 = {i} := by
  ext v
  simp [in_layer,reaches]

omit [DecidableEq V] in
/-- The next layer comprises vertices in the enlarged ball that
were absent from the preceding ball. -/
theorem in_next : v ∈ layer G i (r+1) ↔ reaches G i (r+1) v ∧ ¬ reaches G i r v := by
  rw [in_layer]
  exact ⟨fun h => ⟨h.1,h.2 r (by omega)⟩,
    fun h => ⟨h.1,fun _ hk hv => h.2 (further hv (by omega))⟩⟩

omit [DecidableEq V] in
/-- The layers are pairwise disjoint. -/
theorem separate (G : SimpleGraph V) (i : V) (hr : r ≠ n) :
    Disjoint (layer G i r) (layer G i n) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  rw [in_layer] at hv hw
  rcases lt_or_gt_of_ne hr with h|h
  · exact hw.2 _ h hv.1
  exact hv.2 _ h hw.1

omit [DecidableEq V] in
/-- A shortest path to any nonroot has a predecessor in the previous
layer, even before excluding short cycles. -/
theorem predecessor (hv : v ∈ layer G i (r+1)) :
    ∃ w ∈ layer G i r, G.Adj w v := by
  obtain ⟨ha,hb⟩ := in_next.mp hv
  rw [reaches] at ha
  obtain ⟨w,hw,he⟩ := ha.resolve_left hb
  refine ⟨w,in_layer.mpr ⟨hw,?_⟩,he⟩
  intro k hk hu
  exact hb (further (step hu he) hk)

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
