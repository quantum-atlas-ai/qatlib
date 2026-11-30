/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QsampleCoup25.MainResults.GrandCouplingKraus
import Mathlib.Algebra.BigOperators.Fin

open Qatlib.Papers.QsampleCoup25.MainResults
open Qatlib.Papers.QsampleCoup25.MainResults
open Qatlib.Concepts.AdaptiveCP.BranchTrace

namespace QatlibTests.QsampleCoup25GrandCoupling

private noncomputable def mass (_ : Fin 2) : ℝ := 1 / 2

private def reset (r _ : Fin 2) : Fin 2 := r

example (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2) :
    qCoup mass (grandTransition mass reset) M x y = M.trace / 2 := by
  rw [grand_coupling_apply]
  simp only [mass, reset, Fin.sum_univ_two, Matrix.trace, Matrix.diag]
  have h : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [h]

example : CompletelyPositive (grandCouplingMap mass mass reset) :=
  grand_coupling_completely_positive mass mass reset

example (M : Matrix (Fin 2) (Fin 2) ℝ) :
    grandCouplingMap mass mass reset (M.map Complex.ofReal) =
      (qCoup mass (grandTransition mass reset) M).map Complex.ofReal :=
  grand_coupling_map_of_real mass mass reset (fun _ ↦ by norm_num [mass]) M

end QatlibTests.QsampleCoup25GrandCoupling
