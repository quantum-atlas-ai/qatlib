/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TriangleSpar26.Sampling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open Qatlib.Concepts.MotifCuts.PairExpansion
open Qatlib.Papers.TriangleSpar26.Sampling

private def key : Triple (Fin 3) := (0, 1, 2)

private def side (v : Fin 3) : Bool := v == 0

private def weights (u _v : Fin 3) : ℝ := if u = 0 then 2 else 3

example : expandedCut {key} weights side = 24 := by
  rw [expandedCut_eq_twice]
  have h : crosses side key = true := rfl
  simp only [triangleCut, Finset.sum_singleton, h, ite_true]
  norm_num [triangleWeight, weights, key]

example : implicitWeight (1 / 2) 3 [⟨true, false⟩, ⟨false, true⟩, ⟨false, true⟩] = 12 := by
  rw [implicit_eq_iterated]
  norm_num [updateWeight]

example : implicitWeight (1 / 2) 3 [⟨false, false⟩, ⟨true, true⟩] = 0 := by
  rw [implicit_eq_iterated]
  norm_num [updateWeight]
