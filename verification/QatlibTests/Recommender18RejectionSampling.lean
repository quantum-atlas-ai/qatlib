/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Recommender18.MainResults.ColumnRejectionSampling
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Qatlib.Papers.Recommender18.MainResults

namespace QatlibTests.Recommender18RejectionSampling

private noncomputable def entries : Fin 3 → Fin 2 → ℝ :=
  ![![2, -1], ![1, 1], ![0, 0]]

/-- Cancellation leaves squared norm five in the combined vector. -/
private theorem combined_energy : combinedEnergy entries = 5 := by
  norm_num [combinedEnergy, combinedRow, entries, Fin.sum_univ_three, Fin.sum_univ_two]

/-- The individual weighted columns together have squared weight seven. -/
private theorem total_energy : totalEnergy entries = 7 := by
  norm_num [totalEnergy, rowEnergy, entries, Fin.sum_univ_three, Fin.sum_univ_two]

example : rowAcceptance entries 0 = 1 / 10 := by
  norm_num [rowAcceptance, combinedRow, rowEnergy, entries, Fin.sum_univ_two]

example : rowProposal entries 2 = 0 ∧ rowAcceptance entries 2 = 0 := by
  rw [rowProposal, total_energy]
  norm_num [rowAcceptance, combinedRow, rowEnergy, entries, Fin.sum_univ_two]

example : successProbability entries = 5 / 14 := by
  rw [successProbability_eq, combined_energy, total_energy]
  norm_num

example : acceptedMass entries 1 / successProbability entries = 4 / 5 := by
  rw [conditional_acceptedLaw entries (by rw [combined_energy]; norm_num), combined_energy]
  norm_num [combinedRow, entries, Fin.sum_univ_two]

example : (∑' t : ℕ, (1 - successProbability entries) ^ t * acceptedMass entries 0) = 1 / 5 := by
  rw [repeated_acceptedLaw entries (by rw [combined_energy]; norm_num), combined_energy]
  norm_num [combinedRow, entries, Fin.sum_univ_two]

example : (∑' t : ℕ, (1 - successProbability entries) ^ t) = 14 / 5 := by
  rw [expected_trialCount entries (by rw [combined_energy]; norm_num), combined_energy, total_energy]
  norm_num

end QatlibTests.Recommender18RejectionSampling
