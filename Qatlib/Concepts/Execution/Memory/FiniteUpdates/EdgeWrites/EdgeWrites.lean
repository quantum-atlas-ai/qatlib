/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite edge-set distances and write budgets

The cardinality of an edge-set symmetric difference bounds the number of membership updates.
The triangle inequality adds these costs along a trace or across several exact endpoint pairs.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators symmDiff

@[expose] public section

namespace Qatlib.Concepts.FiniteUpdates.EdgeWrites

/-- Hamming distance between explicit edge membership maps. -/
def edgeDiff {E : Type} [DecidableEq E] (a b : Finset E) : ℕ :=
  (a ∆ b).card

/-- Every edge changed end to end changes on at least one substep. -/
theorem edge_diff_triangle {E : Type} [DecidableEq E] (a b c : Finset E) :
    edgeDiff a c ≤ edgeDiff a b + edgeDiff b c := by
  unfold edgeDiff
  exact (Finset.card_le_card (symmDiff_triangle a b c)).trans (Finset.card_union_le _ _)

/-- After finitely many local writes the distance is bounded by total write capacity. -/
theorem edge_write_lower {E : Type} [DecidableEq E] (cap q : ℕ)
    (state : ℕ → Finset E)
    (hloc : ∀ i < q, edgeDiff (state i) (state (i+1)) ≤ cap) :
    edgeDiff (state 0) (state q) ≤ q*cap := by
  induction q with
  | zero => simp [edgeDiff]
  | succ q ih =>
    have hprev := ih (fun i hi => hloc i (Nat.lt_succ_of_lt hi))
    have hnext := hloc q (Nat.lt_succ_self q)
    rw [Nat.succ_mul]
    exact (edge_diff_triangle (state 0) (state q) (state (q+1))).trans
      (Nat.add_le_add hprev hnext)

/-- Charging each interval of exact physical evolution bounds cumulative edge changes. -/
theorem cumulative_write_lower {E : Type} [DecidableEq E] {T : ℕ} (cap : ℕ)
    (operations : Fin T → ℕ) (physical : Fin T → Finset E × Finset E)
    (trace : Fin T → ℕ → Finset E)
    (hstart : ∀ t, trace t 0 = (physical t).1)
    (hend : ∀ t, trace t (operations t) = (physical t).2)
    (hloc : ∀ t i, i < operations t → edgeDiff (trace t i) (trace t (i+1)) ≤ cap) :
    (∑ t : Fin T, edgeDiff (physical t).1 (physical t).2) ≤
      ∑ t : Fin T, operations t * cap := by
  apply Finset.sum_le_sum
  intro t _
  rw [← hstart t, ← hend t]
  exact edge_write_lower cap (operations t) (trace t) (hloc t)

end Qatlib.Concepts.FiniteUpdates.EdgeWrites
