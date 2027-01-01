/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Failure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reach probabilities for first-trigger execution with fresh stages
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw


/-- Probability of making the call at index i. There is no decision or
query charge at a later index unless all previous calls returned a label
below the threshold. -/
def reach (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ) :=
  ∏ j ∈ Finset.range i, delay hN S k j

/-- Conditional distribution restricted to the labels which stop a call. -/
def stopped (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ)
    (z : Fin (adaptiveGrid i)) := if ready k z then (stage hN S i).prob z else 0

/-- Probability of reaching this index and first stopping here with this
label. -/
def atom (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ) (z : Fin (adaptiveGrid i)) :=
  reach hN S k i * stopped hN S k i z

variable (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ)

theorem reach_first : reach hN S k 0 = 1 := by simp [reach]

theorem reach_step : reach hN S k (i+1) = reach hN S k i * delay hN S k i :=
  Finset.prod_range_succ _ _

theorem reach_nonneg : 0 ≤ reach hN S k i :=
  Finset.prod_nonneg (fun j _ => delay_nonneg hN S k j)

theorem reach_le : reach hN S k i ≤ 1 := by
  induction i with
  | zero => exact (reach_first hN S k).le
  | succ i ih =>
    rw [reach_step]
    exact (mul_le_of_le_one_right (reach_nonneg hN S k i) (delay_le hN S k i)).trans ih

/-- No positive count is ever returned on the empty input. -/
theorem empty_reach (hk : 0 < k) (hS : S.card = 0) : reach hN S k i = 1 := by
  unfold reach
  exact Finset.prod_eq_one fun j _ => empty_delay hN S k j hk hS

theorem atom_nonneg (z : Fin (adaptiveGrid i)) : 0 ≤ atom hN S k i z := by
  apply mul_nonneg (reach_nonneg hN S k i)
  unfold stopped
  split
  · exact (stage hN S i).nonneg z
  · exact le_rfl

/-- The exit probabilities and the surviving mass exhaust each call. -/
theorem atom_total : ∑ z, atom hN S k i z = reach hN S k i - reach hN S k (i+1) := by
  unfold atom stopped
  rw [← Finset.mul_sum,← Finset.sum_filter,reach_step]
  change reach hN S k i * exitMass hN S k i = _
  linarith only [congrArg (reach hN S k i * ·) (partition hN S k i)]

/-- At a finite horizon the probability unspent on stopped labels is
exactly the chance of reaching that horizon. -/
theorem exhausted : reach hN S k i + ∑ j ∈ Finset.range i, ∑ z, atom hN S k j z = 1 := by
  simp_rw [atom_total]
  rw [Finset.sum_range_sub',reach_first]
  ring

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
