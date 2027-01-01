/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Partition

@[expose] public section

/-!
# From vertex degrees to the number of clauses in (6.19)

An isolated site contributes zero. Only nonemptiness of each
scope and the upper occurrence bound enter the count.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open Dependence

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ} (R : Fin m → Finset V)

/-- Every nonempty clause contributes at least one incidence. -/
theorem incidence (hn : ∀ i, (R i).Nonempty) : m ≤ ∑ j, (atVertex R j).card := by
  have he (j : V) : (atVertex R j).card =
      ∑ i, if j ∈ R i then (1:ℕ) else 0 := by simp [atVertex]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hi (i : Fin m) : 1 ≤ ∑ j, if j ∈ R i then (1:ℕ) else 0 := by
    simpa using Finset.card_pos.mpr (hn i)
  exact le_trans (le_of_eq (by simp : m = ∑ _i : Fin m, (1:ℕ))) (Finset.sum_le_sum fun i _ => hi i)

/-- The sum of square roots is at least m divided by √D. -/
theorem root_count (hn : ∀ i, (R i).Nonempty) (hd : ∀ j, (atVertex R j).card ≤ D)
    (hD : 0 < D) :
    (m:ℝ)/Real.sqrt D ≤ ∑ j, Real.sqrt (atVertex R j).card := by
  rw [div_le_iff₀ (by positivity),Finset.sum_mul]
  have hs : (m:ℝ) ≤ ∑ j, ((atVertex R j).card : ℝ) := by exact_mod_cast incidence R hn
  refine hs.trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (le_of_eq (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm) ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hd j)))
    (Real.sqrt_nonneg _)

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
