/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# First visits after reserving an allowance for each root proposal

The reserve is independent of the starting string. This lets us use a coarse
upper bound on the initial density only for the small part of the probability
which remains beyond the reserve.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Indicator that both the root and all leaves are on. -/
def reward (z : State n) : ℝ := if goal z then 1 else 0

/-- Probability left after allowing for rare root changes outside the cap. -/
def excess (l : List (Trial n)) (z : State n) :=
  max 0 (success l z.1 z.2 - l.length * allowance n)

/-- The reserve leaves a nonnegative quantity. -/
theorem excess_nonneg (l : List (Trial n)) (z : State n) : 0 ≤ excess l z :=
  le_max_left _ _

/-- Restoring the reserve covers the visit probability at every starting point. -/
theorem restore (l : List (Trial n)) (z : State n) :
    success l z.1 z.2 ≤ excess l z + l.length * allowance n :=
  sub_le_iff_le_add.mp (le_max_right _ _)

/-- A run of length zero pays exactly the current reward. -/
theorem excess_nil (z : State n) : excess [] z = reward z := by
  simp only [excess,success,List.length_nil,Nat.cast_zero,zero_mul,sub_zero,hit,reward]
  split <;> simp

/-- A hit at the starting point contributes at most one. Otherwise
the one-step expectation of the remaining excess suffices. -/
theorem excess_step (c : Trial n) (l : List (Trial n)) (z : State n) :
    excess (c::l) z ≤ reward z + step energy proposal c (excess l) z := by
  have ha := allowance_nonneg n
  have hp : 0 ≤ step energy proposal c (excess l) z :=
    propose_nonneg _ _ _ _ (excess_nonneg l)
  have hr : 0 ≤ reward z := by unfold reward; split <;> simp
  refine max_le (add_nonneg hr hp) ?_
  rw [List.length_cons,Nat.cast_add,Nat.cast_one,success,hit]
  by_cases h : goal z
  · rw [ite_eq_left h,reward,ite_eq_left h]
    exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right hp)
  rw [ite_eq_right h,reward,ite_eq_right h,zero_add]
  let y := proposal c.site z
  let a := c.bath.accept (energy y - energy z)
  have h₁ : 0 ≤ a := (c.bath.bounds _).1
  have h₂ : 0 ≤ 1-a := sub_nonneg.mpr (c.bath.bounds _).2
  change a * success l y.1 y.2 + (1-a) * success l z.1 z.2 - _ ≤
    a * excess l y + (1-a) * excess l z
  linarith [mul_le_mul_of_nonneg_left (restore l y) h₁,
    mul_le_mul_of_nonneg_left (restore l z) h₂]

/-- Bounding visits uniformly before the next root change uses the
same charge on the unique optimal leaf string. -/
theorem reward_le (z : Bits n) : reward (true,z) ≤ charge z := by
  unfold reward
  split
  · next h => exact charge_covers (by rw [h.2]; simp)
  · exact charge_nonneg z

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
