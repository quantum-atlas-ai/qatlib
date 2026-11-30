/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumPDE20.MainResults.TensorGap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.QuantumPDE20

private noncomputable def sampleEig (i : Fin 2) : ℝ := if i = 0 then 0 else 3

example : tensorModeMagnitude sampleEig (fun _ : Fin 2 => 1) = 6 := by
  rw [tensorModeMagnitude, Fin.sum_univ_two]
  norm_num [sampleEig]

example : ∃ v : Fin 2 → Fin 2, tensorModeMagnitude sampleEig v = 3 :=
  tensor_mode_gap_attained sampleEig 3 0 1 (by norm_num [sampleEig]) (by norm_num [sampleEig]) 0
