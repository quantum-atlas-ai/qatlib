/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QShannonWilde11.MainResults.FidelityMetric.GentleOperator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open Qatlib.Papers.QShannonWilde11.MainResults.Model (Dens IsEffect)
open Qatlib.Papers.QShannonWilde11.MainResults.FidelityMetric (gentle_operator)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option autoImplicit false
set_option warningAsError true

private def firstBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, 0]

private noncomputable def halfEffect : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), 0]

private def inputDensity : Dens (Fin 2) :=
  ⟨firstBasis, ⟨Matrix.posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num),
    by simp [firstBasis, Matrix.trace_diagonal, Fin.sum_univ_two]⟩⟩

private theorem halfEffect_isEffect : IsEffect halfEffect := by
  constructor
  · exact Matrix.posSemidef_diagonal_iff.mpr
      (by intro i; fin_cases i <;> norm_num [Complex.nonneg_iff])
  · rw [halfEffect, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff, Complex.sub_re, Complex.sub_im]

/-- A rank-one effect with eigenvalue one half succeeds with probability one half on
the first basis state and obeys the source disturbance bound at that failure level. -/
theorem wilde_gentle_operator_half_probability :
    (halfEffect * inputDensity.val).trace.re = 1 / 2 ∧
      (inputDensity.val - CFC.sqrt halfEffect * inputDensity.val *
        CFC.sqrt halfEffect).traceNorm ≤ 2 * Real.sqrt (1 / 2) := by
  have hs : (halfEffect * inputDensity.val).trace.re = 1 / 2 := by
    change (halfEffect * firstBasis).trace.re = _
    norm_num [halfEffect, firstBasis, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, Complex.div_re]
  refine ⟨hs, gentle_operator inputDensity halfEffect halfEffect_isEffect (1 / 2) ?_⟩
  rw [hs]
  norm_num
