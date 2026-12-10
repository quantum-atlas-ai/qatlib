/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Qatlib.Papers.UnionFind17.MainResults.ClusterGrowth

@[expose] public section

/-!
# The half-edge budget of syndrome validation

[UnionFind17], Algorithm 1 and the proof of Theorem 1, grow a cluster
by half-edges. Splitting each physical edge at its midpoint preserves the
observed syndrome at physical vertices and produces zero syndrome at each
new midpoint. Both halves of a known erased edge are active initially.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

variable {V E : Type*}

/-- Split a physical edge at a vertex labelled by that edge. -/
def subdivide (g : ErasedEdges V E) : ErasedEdges (V ⊕ E) (E × Bool) where
  left e := if e.2 then Sum.inr e.1 else Sum.inl (g.left e.1)
  right e := if e.2 then Sum.inl (g.right e.1) else Sum.inr e.1

/-- The error bit on a physical edge is carried by both of its halves. -/
def liftWord (x : E → ZMod 2) (e : E × Bool) : ZMod 2 := x e.1

/-- A physical syndrome on the subdivision has zero syndrome at every midpoint. -/
def liftSyndrome (observed : V → ZMod 2) : V ⊕ E → ZMod 2
  | Sum.inl v => observed v
  | Sum.inr _ => 0

/-- Both halves of a known erased edge are active before growth starts. -/
def liftErasure (erasure : Finset E) : Finset (E × Bool) :=
  erasure ×ˢ Finset.univ

variable [Fintype E] [DecidableEq E] [DecidableEq V]

/-- Subdivision leaves the physical syndrome unchanged and cancels at midpoints. -/
theorem boundary_lift_word (g : ErasedEdges V E) (x : E → ZMod 2) :
    g.subdivide.boundary (liftWord x) = liftSyndrome (g.boundary x) := by
  funext v
  simp only [boundary, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← (Finset.univ_product_univ (α := E) (β := Bool)), Finset.sum_product]
  cases v with
  | inl v =>
    simp only [liftSyndrome, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    simp [subdivide, liftWord, vertexBit, Pi.single_apply, mul_add, add_comm]
  | inr e =>
    simp only [liftSyndrome]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [Fintype.sum_bool]
    simp [subdivide, liftWord, vertexBit, Pi.single_apply, CharTwo.add_self_eq_zero]

omit [DecidableEq V] in
/-- Every erroneous physical edge outside the erasure contributes two uncovered halves. -/
theorem uncovered_lift_erasure (x : E → ZMod 2) (erasure : Finset E) :
    uncoveredErrors (liftWord x) (liftErasure erasure) =
      uncoveredErrors x erasure ×ˢ Finset.univ := by
  ext e
  simp [uncoveredErrors, liftWord, liftErasure]

/-- The syndrome-validation phase of Algorithm 1 leaves only even clusters
after at most twice the number of errors outside the known erasure. -/
theorem half_edge_validation [Fintype V] (g : ErasedEdges V E)
    (x : E → ZMod 2) (erasure : Finset E) :
    let observed := liftSyndrome (g.boundary x)
    let rounds := 2 * (uncoveredErrors x erasure).card
    let active := g.subdivide.growRounds observed rounds (liftErasure erasure)
    ∀ v, g.subdivide.clusterParity active observed v = 0 := by
  dsimp only
  rw [← g.boundary_lift_word x]
  apply g.subdivide.even_clusters_after_growth
  rw [uncovered_lift_erasure, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm]

end Qatlib.Papers.UnionFind17.MainResults.ErasedEdges
