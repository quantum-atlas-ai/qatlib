/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GroundStPrep17.MainResults.RepeatedOverlap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.GroundStPrep17

noncomputable section

private def amplitudes (i : Fin 2) : ℂ := if i = 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ)

private def overlaps (i : Fin 2) : ℂ := if i = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ)

example :
    ‖amplitudes 0‖ ^ 2 / 4 ≤ 13 / 100 ∧
      (4 / 13 : ℝ) ≤ 4 * (1 / 4 : ℝ) ^ (2 * (1 : ℕ)) / ‖amplitudes 0‖ ^ 2 := by
  have hnorm : (∑ i, ‖amplitudes i‖ ^ 2) = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [amplitudes, Complex.norm_real]
  have hground : 0 < ‖amplitudes 0‖ := by
    norm_num [amplitudes, Complex.norm_real]
  have hkeep : (1 / 2 : ℝ) ≤ ‖overlaps 0‖ ^ (1 : ℕ) := by
    norm_num [overlaps, Complex.norm_real]
  have hleak (i : Fin 2) (hi : i ≠ 0) : ‖overlaps i‖ ≤ 1 / 4 := by
    norm_num [overlaps, hi, Complex.norm_real]
  have htotal : (∑ i, overlapFilterWeight amplitudes overlaps 1 i) = 13 / 100 := by
    rw [Fin.sum_univ_two]
    norm_num [overlapFilterWeight, amplitudes, overlaps, Complex.norm_real]
  have hexcited :
      (∑ i ∈ (Finset.univ : Finset (Fin 2)).erase 0, overlapFilterWeight amplitudes overlaps 1 i) =
        1 / 25 := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase, Finset.sum_singleton]
    norm_num [overlapFilterWeight, amplitudes, overlaps, Complex.norm_real]
  have hfraction :
      (∑ i ∈ (Finset.univ : Finset (Fin 2)).erase 0, overlapFilterWeight amplitudes overlaps 1 i) /
        (∑ i, overlapFilterWeight amplitudes overlaps 1 i) = 4 / 13 := by
    rw [hexcited, htotal]
    norm_num
  have hbound := repeated_overlap_excited_fraction amplitudes overlaps 1 0 (1 / 4)
    hnorm hground hkeep hleak
  exact ⟨htotal ▸ hbound.1, hfraction ▸ hbound.2⟩

example : ‖amplitudes 1 * overlaps 1 ^ (2 : ℕ)‖ ^ 2 = (1 / 400 : ℝ) := by
  rw [← overlapFilterWeight_eq_norm_sq]
  norm_num [overlapFilterWeight, amplitudes, overlaps, Complex.norm_real]
