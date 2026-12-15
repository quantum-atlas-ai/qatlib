/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Triangle weights and the pair expansion

[JiangPeng26], Section 1.1 and Definition F.3, weights each instance by the
product of its three original edge weights. Each instance contributes that
weight to each of its three pairs. Parallel contributions may be summed into
the graph edge weight. A cut crosses exactly two pairs of each crossing triangle.
-/

open scoped BigOperators

namespace Qatlib.Concepts.MotifCuts.PairExpansion

variable {V : Type*}

/-- The three positions of a triangle key. -/
abbrev Triple (V : Type*) := V × V × V

/-- The ascending triples whose three pairs are edges enumerate each triangle once. -/
def triangleKeys [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Triple V) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2

/-- A key belongs to the enumeration exactly when its three sorted pairs are edges. -/
theorem mem_triangleKeys [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : Triple V) : t ∈ triangleKeys G ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2 := by
  simp [triangleKeys]

/-- An instance has the product of its three original weights. -/
noncomputable def triangleWeight (w : V → V → ℝ) (t : Triple V) : ℝ :=
  w t.1 t.2.1 * w t.2.1 t.2.2 * w t.1 t.2.2

/-- A triangle meets both shores if its vertices do not all have the same side. -/
def crosses (shore : V → Bool) (t : Triple V) : Bool :=
  (shore t.1 != shore t.2.1) || (shore t.2.1 != shore t.2.2)

/-- Count the crossing pairs of a triple with their multiplicity. -/
def crossingPairs (shore : V → Bool) (t : Triple V) : ℕ :=
  (if shore t.1 = shore t.2.1 then 0 else 1) +
  (if shore t.2.1 = shore t.2.2 then 0 else 1) +
  (if shore t.1 = shore t.2.2 then 0 else 1)

/-- A crossing triple contributes two crossing pairs and an internal triple contributes none. -/
theorem crossingPairs_eq (shore : V → Bool) (t : Triple V) :
    crossingPairs shore t = if crosses shore t then 2 else 0 := by
  cases ha : shore t.1 <;> cases hb : shore t.2.1 <;> cases hc : shore t.2.2 <;>
    simp [crossingPairs, crosses, ha, hb, hc]

/-- The total weight of the triangle instances crossing a shore. -/
noncomputable def triangleCut (T : Finset (Triple V)) (w : V → V → ℝ) (shore : V → Bool) : ℝ :=
  ∑ t ∈ T, if crosses shore t then triangleWeight w t else 0

/-- The edge cut of the triangle-weighted graph, summed before merging parallel contributions. -/
noncomputable def expandedCut (T : Finset (Triple V)) (w : V → V → ℝ) (shore : V → Bool) : ℝ :=
  ∑ t ∈ T, (crossingPairs shore t : ℝ) * triangleWeight w t

/-- The cut identity in Fact F.4 of [JiangPeng26]. -/
theorem expandedCut_eq_twice (T : Finset (Triple V)) (w : V → V → ℝ) (shore : V → Bool) :
    expandedCut T w shore = 2 * triangleCut T w shore := by
  unfold expandedCut triangleCut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases ht : crosses shore t <;> simp [crossingPairs_eq, ht]

end Qatlib.Concepts.MotifCuts.PairExpansion
