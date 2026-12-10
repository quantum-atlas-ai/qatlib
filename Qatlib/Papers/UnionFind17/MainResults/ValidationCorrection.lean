/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnionFind17.MainResults.ClusterSyndrome
public import Qatlib.Papers.UnionFind17.MainResults.HalfEdgeGrowth

@[expose] public section

/-!
# From validated half-edges to a correction chain

[UnionFind17], Algorithm 1, outputs the fully grown edges for erasure
decoding. Zero syndrome at each artificial midpoint ensures that a
syndrome-realizing half-edge chain descends to a physical chain on those
edges.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

variable {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- The syndrome at an artificial midpoint is the parity of the two adjacent halves. -/
theorem boundary_at_midpoint (g : ErasedEdges V E) (x : E × Bool → ZMod 2) (e : E) :
    g.subdivide.boundary x (Sum.inr e) = x (e, true) + x (e, false) := by
  simp only [boundary, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← (Finset.univ_product_univ (α := E) (β := Bool)), Finset.sum_product]
  calc
    _ = ∑ f, if f = e then x (f, true) + x (f, false) else 0 := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fintype.sum_bool]
      by_cases h : f = e
      · subst f
        simp [subdivide, vertexBit]
      · simp [subdivide, vertexBit, h]
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The original edges whose two halves have both been activated. -/
def fullyGrown (active : Finset (E × Bool)) : Finset E :=
  Finset.univ.filter fun e => (e, false) ∈ active ∧ (e, true) ∈ active

/-- A half-edge chain with the lifted syndrome descends to a supported physical chain. -/
theorem correction_descends (g : ErasedEdges V E) (observed : V → ZMod 2)
    (active : Finset (E × Bool)) (y : E × Bool → ZMod 2)
    (hsupport : ∀ a ∉ active, y a = 0) (hy : g.subdivide.boundary y = liftSyndrome observed) :
    ∃ z : E → ZMod 2, (∀ e ∉ fullyGrown active, z e = 0) ∧ g.boundary z = observed := by
  have pair_equal (e : E) : y (e, true) = y (e, false) := by
    have hzero : y (e, true) + y (e, false) = 0 := by
      rw [← g.boundary_at_midpoint y e, hy]
      rfl
    calc
      y (e, true) = y (e, true) + (y (e, false) + y (e, false)) := by
        rw [CharTwo.add_self_eq_zero, add_zero]
      _ = y (e, false) := by rw [← add_assoc, hzero, zero_add]
  let z (e : E) := y (e, false)
  have hz : liftWord z = y := by
    funext a
    rcases a with ⟨e, b⟩
    cases b
    · rfl
    · exact (pair_equal e).symm
  refine ⟨z, ?_, ?_⟩
  · intro e he
    by_contra hz0
    have hfalse : (e, false) ∈ active := by
      by_contra hn
      exact hz0 (hsupport (e, false) hn)
    have htrue : (e, true) ∈ active := by
      by_contra hn
      apply hz0
      exact (pair_equal e).symm.trans (hsupport (e, true) hn)
    apply he
    simp [fullyGrown, hfalse, htrue]
  · have hEq : liftSyndrome (E := E) (g.boundary z) = liftSyndrome observed := by
      rw [← g.boundary_lift_word z, hz, hy]
    funext v
    exact congrFun hEq (Sum.inl v)

/-- After the half-edge budget from the proof of Theorem 1, the grown physical
edges support a correction with the observed syndrome of the actual error. -/
theorem validated_growth_supports_correction [Fintype V] (g : ErasedEdges V E)
    (x : E → ZMod 2) (erasure : Finset E) :
    let active := g.subdivide.growRounds (liftSyndrome (g.boundary x))
      (2 * (uncoveredErrors x erasure).card) (liftErasure erasure)
    ∃ z : E → ZMod 2, (∀ e ∉ fullyGrown active, z e = 0) ∧ g.boundary z = g.boundary x := by
  dsimp only
  obtain ⟨y, hs, hy⟩ := g.subdivide.exists_correction_on_even_clusters _
    (liftSyndrome (g.boundary x)) (g.half_edge_validation x erasure)
  exact g.correction_descends _ _ y hs hy

/-- Validate known erasures from the observed bits and the physical graph size. -/
noncomputable def validateErasure [Fintype V] (g : ErasedEdges V E)
    (observed : V → ZMod 2) (erasure : Finset E) : Finset (E × Bool) :=
  g.subdivide.growRounds (liftSyndrome observed) (2 * Fintype.card E) (liftErasure erasure)

/-- On a physical syndrome, the size-only budget reaches the same state as the
sharper error-dependent bound. Once every cluster is even, later rounds are fixed. -/
theorem validate_erasure_eq_at_error_budget [Fintype V] (g : ErasedEdges V E)
    (x : E → ZMod 2) (erasure : Finset E) :
    g.validateErasure (g.boundary x) erasure =
      g.subdivide.growRounds (liftSyndrome (g.boundary x))
        (2 * (uncoveredErrors x erasure).card) (liftErasure erasure) := by
  unfold validateErasure
  have hle : 2 * (uncoveredErrors x erasure).card ≤ 2 * Fintype.card E :=
    Nat.mul_le_mul_left 2 (Finset.card_le_univ _)
  rw [← Nat.add_sub_of_le hle, grow_rounds_add]
  exact g.subdivide.grow_rounds_eq_of_even _ _ (g.half_edge_validation x erasure) _

/-- Syndrome validation using only the observed bits yields fully grown edges
supporting a correction to the actual error syndrome. -/
theorem observed_validation_supports_correction [Fintype V] (g : ErasedEdges V E)
    (x : E → ZMod 2) (erasure : Finset E) :
    ∃ z : E → ZMod 2,
      (∀ e ∉ fullyGrown (g.validateErasure (g.boundary x) erasure), z e = 0) ∧
        g.boundary z = g.boundary x := by
  rw [g.validate_erasure_eq_at_error_budget x erasure]
  exact g.validated_growth_supports_correction x erasure

end Qatlib.Papers.UnionFind17.MainResults.ErasedEdges
