/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QAOASupremacy16.CountGadgets.FlagPostselection
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.QAOASupremacy16.CountGadgets

example : markPermutation id (true, false) = (true, true) := rfl

example : markedAmplitude id false = 0 := by simp [marked_amplitude_eq]

example : selectionMass (id : Bool → Bool) = 1 / 2 := by
  have h : (Finset.univ.filter fun x : Bool => id x = true).card = 1 := by decide
  rw [selection_mass_eq, h]
  norm_num

example : selectionMass (fun _ : Bool => false) = 0 := by simp [selection_mass_eq]

example : conditionedAmplitude id true = 1 ∧ conditionedAmplitude id false = 0 := by
  have hmarked : ∃ x : Bool, id x = true := ⟨true, rfl⟩
  have hcard : (Finset.univ.filter fun x : Bool => id x = true).card = 1 := by decide
  constructor
  · rw [conditioned_amplitude_eq id hmarked true, hcard]
    simp
  · simpa using conditioned_amplitude_eq id hmarked false
