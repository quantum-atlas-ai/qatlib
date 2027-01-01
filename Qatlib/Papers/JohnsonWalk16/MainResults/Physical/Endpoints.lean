/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Small subsets and the exact range of nonempty shells

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
variable {n k d : ℕ} {u v w : JohnsonVertex n k}

/-- A one-point exchange is exactly the condition of sharing k minus
one symbols, with the empty set case included by the increment. -/
theorem shared (v w : JohnsonVertex n k) :
    (johnsonGraph n k).Adj v w ↔ (v.val ∩ w.val).card + 1 = k := by
  have h := Finset.card_sdiff_add_card_inter v.val w.val
  rw [v.property] at h
  change (v.val \ w.val).card = 1 ↔ _
  omega

/-- At k equal to one every two distinct vertices are adjacent. -/
theorem complete (v w : JohnsonVertex n 1) :
    (johnsonGraph n 1).Adj v w ↔ v ≠ w := by
  have h := distance_le v w
  change exchangeDistance v w = 1 ↔ ¬ v = w
  rw [← (zero_iff v w).not]
  omega

/-- At k equal to two the edges are unordered pairs of distinct
two-subsets sharing one symbol. -/
theorem triangular (v w : JohnsonVertex n 2) :
    (johnsonGraph n 2).Adj v w ↔ (v.val ∩ w.val).card = 1 := by
  rw [shared]
  omega

/-- The exchange distance is also bounded by the number of symbols
outside the marked set. -/
theorem complement_bound (v w : JohnsonVertex n k) : exchangeDistance v w ≤ n-k := by
  have h : v.val \ w.val ⊆ Finset.univ \ w.val :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
  refine (Finset.card_le_card h).trans_eq ?_
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fin,w.property]

/-- Every distance layer claimed in Section 3 is inhabited precisely
within the combinatorially permitted range. -/
theorem nonempty_shell (w : JohnsonVertex n k) :
    0 < shellCount w d ↔ d ≤ min k (n-k) := by
  constructor
  · intro h
    obtain ⟨⟨v,rfl⟩⟩ := Fintype.card_pos_iff.mp h
    exact le_min (distance_le v w) (complement_bound v w)
  intro h
  exact shellCount_pos w d (le_min_iff.mp h).1 (le_min_iff.mp h).2

/-- The exact diameter, also when k exceeds half the ground set. -/
theorem exact_diameter (hn : k ≤ n) : (johnsonGraph n k).diam = min k (n-k) := by
  obtain ⟨w⟩ := (connected hn).nonempty
  obtain ⟨⟨v,hv⟩⟩ := Fintype.card_pos_iff.mp
    ((nonempty_shell (d := min k (n-k)) w).mpr le_rfl)
  have bound : (johnsonGraph n k).ediam = ↑(min k (n-k)) := by
    apply le_antisymm
    · apply SimpleGraph.ediam_le_of_edist_le
      intro a b
      rw [← (distance a b).1.coe_dist_eq_edist,(distance a b).2]
      exact_mod_cast le_min (distance_le a b) (complement_bound a b)
    · have h := SimpleGraph.edist_le_ediam (G := johnsonGraph n k) (u := v) (v := w)
      rw [← (distance v w).1.coe_dist_eq_edist,(distance v w).2,hv] at h
      exact h
  rw [SimpleGraph.diam,bound,ENat.toNat_natCast]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
