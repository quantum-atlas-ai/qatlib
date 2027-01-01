/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.RandomizedCheck

@[expose] public section

/-!
# A reliable dense instance and its first-round probabilities

Four of five indices are marked and the other index accepts on
one of ten equiprobable tapes. This instance of the assumptions in
[HoyerMoscaDeWolf2003, p. 4] distinguishes the total checker sum
from its normalized flag probability and tests the signs on pp. 5–6.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search.Dense

open Finset

/-- Exactly the first four addresses are marked. -/
def labels (i : Fin 5) : Bool := decide (i ≠ 4)

/-- Marked addresses always pass. The remaining address only passes
on the first of ten equally likely tapes. -/
def test (_ : Unit) (i : Fin 5) (c : Fin 10) : Bool := labels i || decide (c = 0)

/-- An actual unitary checker for the five-address instance. -/
def checker := randomChecker test 0

/-- The dense instance satisfies the two-sided promise of the paper. -/
theorem reliable : checker.Reliable () labels := by
  rw [checker, randomChecker_reliable]
  intro i
  rw [fraction, count_eq]
  cases h : labels i <;> norm_num [test, h]

/-- True addresses have positive-flag probability one, the remaining
address has positive-flag probability one tenth. -/
theorem yes (i : Fin 5) :
    checker.yes () i = if labels i then 1 else 1 / 10 := by
  have hm : checker.yes () i = fraction (test () i) :=
    randomChecker_measure test 0 () i id
  rw [hm, fraction, count_eq]
  cases h : labels i <;> norm_num [test, h]

/-- The literal unnormalized sum of positive-flag probabilities exceeds one. -/
theorem checker_sum : (∑ i, checker.yes () i) = 41 / 10 := by
  simp only [yes, Fin.sum_univ_succ]
  norm_num [labels, Fin.ext_iff]

/-- The actual measured flag has probability 41/50 after normalizing by five. -/
theorem flag_probability : (firstRound checker 0).prob () Prod.snd = 41 / 50 := by
  rw [first_average, checker_sum]
  norm_num

/-- In the same instance the initial false-positive amplitude is nonzero. -/
theorem false_mass : bad checker () labels 0 0 = 1 / 50 := by
  rw [bad, round, Experiment.flagged, first_joint checker 0 () (fun i => !(labels i))]
  simp only [yes, Fin.sum_univ_succ]
  norm_num [labels, Fin.ext_iff]

end Qatlib.Papers.BndErrSearch03.MainResults.Search.Dense
