/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QFieldTheory11.FieldGrid.FiniteFieldCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.QFieldTheory11

private noncomputable def law : FinDist (Fin 2) where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

private def field (outcome site : Fin 2) : ℝ :=
  if outcome = 0 ∧ site = 1 then -2 else 1

example : fieldDiscardedMass law field 1 = 1 / 2 := by
  classical
  norm_num [fieldDiscardedMass, law, field, Fin.sum_univ_two, Fin.exists_fin_two]

example : fieldRetainedMass law field 1 = 1 / 2 := by
  linarith [field_retained_add_discarded law field 1,
    show fieldDiscardedMass law field 1 = 1 / 2 by
      classical
      norm_num [fieldDiscardedMass, law, field, Fin.sum_univ_two, Fin.exists_fin_two]]
