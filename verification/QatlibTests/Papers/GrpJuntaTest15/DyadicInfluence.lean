/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GrpJuntaTest15.MainResults.DyadicInfluence
import Mathlib.Tactic.NormNum

set_option warningAsError true
set_option autoImplicit false

open Finset
open scoped BigOperators
open Qatlib.Papers.GrpJuntaTest15.MainResults

private def bothInfluential : Fin 2 → ℝ := fun _ => 1

private theorem padded_tail :
    (∑ j ∈ Ico 1 (200 * 1), paddedInfluence bothInfluential j) = 1 := by
  rw [sum_eq_single 1]
  · norm_num [paddedInfluence, bothInfluential]
  · intro j hj hne
    have hj' := (mem_Ico.mp hj).1
    have hjn : ¬ j < 2 := by omega
    simp [paddedInfluence, hjn]
  · simp

example :
    ∃ ℓ ≤ Nat.log 2 200,
      1 + 2 ^ ℓ ≤ (univ.filter (fun i => influenceThreshold 1 1 ℓ ≤ bothInfluential i)).card := by
  rcases lemma4_3_influence_alternatives bothInfluential (fun _ _ _ => le_rfl)
      (fun _ => zero_le_one) (k := 1) (ε := 1) (by decide) (by norm_num) with h | h
  · rw [padded_tail] at h
    norm_num at h
  · simpa using h
