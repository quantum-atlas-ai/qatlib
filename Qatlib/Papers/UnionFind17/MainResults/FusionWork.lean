/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnionFind17.MainResults.WeightedPointers
public import Qatlib.Papers.UnionFind17.MainResults.HalfEdgeGrowth

@[expose] public section

/-!
# Counting fusion candidates and endpoint pointer work

[UnionFind17], Algorithms 1 and 2, detect fusion candidates when
previously inactive support becomes active. Each activated half-edge
can be charged only once. Charging two endpoint searches per such
event gives a concrete logarithmic bound for the ranked pointer
work of the fusion phase.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]

/-- Count each newly active support flag once when it first changes. -/
noncomputable def activationWrites (g : ErasedEdges V E) (observed : V → ZMod 2) :
    ℕ → Finset E → ℕ
  | 0, _ => 0
  | n + 1, active => ((g.grow observed active) \ active).card +
      activationWrites g observed n (g.grow observed active)

omit [DecidableEq V] in
/-- All support writes correspond exactly to the increase in activated
support, because a previous active flag is never cleared. -/
theorem activation_writes_balance (g : ErasedEdges V E) (observed : V → ZMod 2)
    (n : ℕ) (active : Finset E) :
    g.activationWrites observed n active + active.card = (g.growRounds observed n active).card := by
  induction n generalizing active with
  | zero => simp [activationWrites, growRounds]
  | succ n ih =>
    have hnext := ih (g.grow observed active)
    have hnow := Finset.card_sdiff_add_card_eq_card (g.subset_grow observed active)
    simp only [activationWrites, growRounds]
    omega

omit [DecidableEq V] in
/-- The execution never activates more than two half-edges per
physical edge, independent of how many rounds are taken. -/
theorem half_edge_writes_budget (g : ErasedEdges V E) (observed : V → ZMod 2)
    (rounds : ℕ) (erasure : Finset E) :
    g.subdivide.activationWrites (liftSyndrome observed) rounds (liftErasure erasure) ≤
      2 * Fintype.card E := by
  have h := g.subdivide.activation_writes_balance (liftSyndrome observed) rounds (liftErasure erasure)
  have hcap := Finset.card_le_univ
    (g.subdivide.growRounds (liftSyndrome observed) rounds (liftErasure erasure))
  rw [Fintype.card_prod, Fintype.card_bool] at hcap
  omega

end Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

namespace Qatlib.Papers.UnionFind17.MainResults

/-- The exact charged pointer work of the two Find/Compress traces
for each activated support. The snapshots may change between
searches, as roots merge and compression rewrites their paths. -/
def twoEndpointPointerWork {V : Type*} [DecidableEq V] {n events : ℕ}
    (state : Fin events → Bool → WeightedForest V n) (vertex : Fin events → Bool → V) :
    ℕ := ∑ i, ∑ b : Bool, (2 * ((state i b).toRanked.findTrace (vertex i b)).2.length + 1)

/-- The combined access bound uses at most two Find/Compress calls per
new half-edge and the actual per-call trace lengths. -/
theorem two_endpoint_pointer_work_bound {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (g : ErasedEdges V E) (observed : V → ZMod 2)
    (rounds : ℕ) (erasure : Finset E) :
    let events := g.subdivide.activationWrites (ErasedEdges.liftSyndrome observed) rounds
      (ErasedEdges.liftErasure erasure)
    ∀ (states : Fin events → Bool → WeightedForest V (Fintype.card V))
      (vertices : Fin events → Bool → V),
      twoEndpointPointerWork states vertices ≤
        4 * Fintype.card E * (2 * Nat.log 2 (Fintype.card V) + 1) := by
  dsimp only
  intro states vertices
  let events := g.subdivide.activationWrites (ErasedEdges.liftSyndrome observed) rounds
    (ErasedEdges.liftErasure erasure)
  have hb : events ≤ 2 * Fintype.card E := g.half_edge_writes_budget observed rounds erasure
  unfold twoEndpointPointerWork
  calc
    _ ≤ ∑ _i : Fin events, ∑ _b : Bool, (2 * Nat.log 2 (Fintype.card V) + 1) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ =>
        Nat.add_le_add_right
          (Nat.mul_le_mul_left 2 ((states i b).weighted_find_bound (vertices i b)).2) 1
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      rw [← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      change events * 2 ≤ 4 * Fintype.card E
      omega

end Qatlib.Papers.UnionFind17.MainResults
