/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChangeEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reversible switching on labelled regular graphs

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
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}


/-- Intermediate graph with both occupied edges removed. -/
def removed (G : SimpleGraph V) (u v x y : V) := erase (erase G u v) x y

/-- Replace occupied edges uv and xy by ux and vy. -/
def swapped (G : SimpleGraph V) (u v x y : V) := put (put (removed G u v x y) u x) v y

/-- All conditions needed to invert the two-edge switch. -/
structure Valid (G : SimpleGraph V) (u v x y : V) : Prop where
  /-- First old edge. -/
  first : G.Adj u v
  /-- Second old edge, distinct from the first. -/
  second : (erase G u v).Adj x y
  /-- First inserted edge is not a loop. -/
  left : u ≠ x
  /-- Second inserted edge is not a loop. -/
  right : v ≠ y
  /-- First insertion increases the edge count. -/
  vacant : ¬ (removed G u v x y).Adj u x
  /-- Second insertion increases the edge count. -/
  last : ¬ (put (removed G u v x y) u x).Adj v y

omit [Fintype V] [DecidableEq V] in
/-- Reversibility for fixed endpoints, so the counting argument
does not identify distinct labelled input graphs. -/
theorem Valid.injective (h : Valid G u v x y) (ha : Valid A u v x y)
    (he : swapped G u v x y = swapped A u v x y) : G = A := by
  have hs := congrArg (fun H => erase H v y) he
  simp only [swapped,erase_put h.last,erase_put ha.last] at hs
  have ht := congrArg (fun H => erase H u x) hs
  simp only [erase_put h.vacant,erase_put ha.vacant] at ht
  exact erase_injective h.first ha.first (erase_injective h.second ha.second ht)

/-- Each labelled degree is unchanged. -/
theorem Valid.degree (h : Valid G u v x y) (i : V) :
    valence (swapped G u v x y) i = valence G i := by
  rw [swapped,put_degree h.last h.right,put_degree h.vacant h.left,removed]
  linarith [erase_degree h.first i,erase_degree h.second i]

omit [Fintype V] [DecidableEq V] in
/-- Both new edges are present after switching. -/
theorem Valid.new_edges (h : Valid G u v x y) :
    (swapped G u v x y).Adj u x ∧ (swapped G u v x y).Adj v y :=
  ⟨put_le _ v y (put_edge _ h.left),put_edge _ h.right⟩

omit [Fintype V] [DecidableEq V] in
/-- The double deletion is a subgraph of the output. -/
theorem keeps (G : SimpleGraph V) (u v x y : V) :
    removed G u v x y ≤ swapped G u v x y :=
  (put_le _ u x).trans (put_le _ v y)

/-- All degrees equal k. This definition is independent of decisions
about adjacency in the finite degree sums. -/
def UniformDegree (G : SimpleGraph V) (k : ℕ) := ∀ i, valence G i = k

omit [DecidableEq V] in
/-- Agreement with the standard graph-theoretic notion of regularity. -/
theorem uniform_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    UniformDegree G k ↔ G.IsRegularOfDegree k := by
  simp [UniformDegree,IsRegularOfDegree,valence_eq]

/-- The switch is internal to the family of regular graphs. -/
theorem Valid.regular (h : Valid G u v x y) (hg : UniformDegree G k) :
    UniformDegree (swapped G u v x y) k :=
  fun i => (h.degree i).trans (hg i)

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
