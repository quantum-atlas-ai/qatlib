/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Register
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Connectivity of the legal hypercube

Deleting an occupied vertex is always a legal move. Iterating
connects every legal string to the empty one, giving the
connectivity needed for the Perron–Frobenius argument in Section VII.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent

open SimpleGraph

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The graph underlying the walk in Eq. (40). -/
def walkGraph : SimpleGraph (Legal G) where
  Adj x y := distance G x y = 1
  symm := ⟨fun x y h => (distance_comm G x y).symm.trans h⟩
  loopless := ⟨fun x h => by simp [distance] at h⟩

/-- Every move has positive real weight one. -/
theorem move_iff (x y : Legal G) : (walkGraph G).Adj x y ↔ mixer G x y = 1 := by
  simp [walkGraph,mixer]

/-- Every nonempty independent set has a legal neighbor of strictly
smaller size, obtained by unsetting one occupied bit. -/
theorem remove_one (x : Legal G) (h : (support G x).Nonempty) :
    ∃ y, (walkGraph G).Adj x y ∧ (support G y).card < (support G x).card := by
  classical
  obtain ⟨a,ha⟩ := h
  have ht := (Finset.mem_filter.mp ha).2
  let y : Legal G := {
    bits := fun v => if v = a then false else x.bits v
    valid := by
      intro u v huv hu
      split at hu
      · contradiction
      split
      · rfl
      exact x.valid _ _ huv hu
  }
  have he : (Finset.univ.filter fun v => x.bits v ≠ y.bits v) = {a} := by
    ext v
    by_cases hv : v = a <;> simp [y,hv,ht]
  have hs : support G y = (support G x).erase a := by
    ext v
    by_cases hv : v = a <;> simp [y,support,hv]
  refine ⟨y,show distance G x y = 1 by rw [distance,he,Finset.card_singleton],?_⟩
  rw [hs]
  exact Finset.card_erase_lt_of_mem ha

/-- The legal state space stays connected even if the input graph
itself is disconnected. -/
theorem walk_connected : (walkGraph G).Connected := by
  have ht (n : ℕ) (x : Legal G) (h : (support G x).card ≤ n) :
      (walkGraph G).Reachable x (empty G) := by
    induction n generalizing x with
    | zero =>
      have he : cost G x = 0 := Nat.cast_eq_zero.mpr (Nat.eq_zero_of_le_zero h)
      rw [(cost_zero_iff G x).mp he]
    | succ n ih =>
      by_cases he : (support G x).Nonempty
      · obtain ⟨y,hy,hc⟩ := remove_one G x he
        exact hy.reachable.trans (ih y (by omega))
      · exact ih x (by rw [Finset.not_nonempty_iff_eq_empty.mp he]; simp)
  have h (x : Legal G) := ht (support G x).card x le_rfl
  exact ⟨fun x y => (h x).trans (h y).symm⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Independent
