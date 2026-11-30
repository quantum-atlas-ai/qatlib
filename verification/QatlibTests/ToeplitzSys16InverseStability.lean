/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ToeplitzSys16.InverseError.InverseStability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

open Qatlib.Papers.ToeplitzSys16.InverseError

namespace QatlibTests.ToeplitzSys16InverseStability

private noncomputable def identityMap : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

example : ‖identityMap 5 - (4 : ℝ)‖ ≤ 5 / 3 := by
  let C : ℝ →L[ℝ] ℝ := (5 / 4 : ℝ) • identityMap
  have hC : C 4 = 5 := by norm_num [C, identityMap]
  have hPert : ‖identityMap.comp (C - identityMap)‖ ≤ (1 / 4 : ℝ) := by
    have hEq : identityMap.comp (C - identityMap) = (1 / 4 : ℝ) • identityMap := by
      apply ContinuousLinearMap.ext
      intro v
      simp [C, identityMap]
      ring
    rw [hEq, norm_smul, Real.norm_eq_abs]
    norm_num [identityMap, ContinuousLinearMap.norm_id]
  have h := inverse_action_error identityMap C identityMap 5 4 (1 / 4) hC
    (by simp [identityMap]) (by norm_num) hPert
  norm_num [identityMap] at h ⊢

private def eigenvalue (i : Fin 2) : ℝ := if i = 0 then 2 else 1

private noncomputable def b (_ : Fin 2) : ℂ := (Real.sqrt (1 / 2) : ℝ)

example : (1 / 4 : ℝ) ≤ ∑ i, Complex.normSq (reciprocalAmplitude 1 eigenvalue b i) := by
  have hLower (i : Fin 2) : 1 ≤ eigenvalue i := by fin_cases i <;> norm_num [eigenvalue]
  have hUpper (i : Fin 2) : eigenvalue i ≤ 2 := by fin_cases i <;> norm_num [eigenvalue]
  have hNorm : (∑ i, Complex.normSq (b i)) = 1 := by
    norm_num [Fin.sum_univ_two, b, Complex.normSq_ofReal, Real.sq_sqrt]
  have h := (reciprocal_success_bounds 1 2 eigenvalue b (by norm_num) hLower hUpper hNorm).1
  calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    _ ≤ _ := h

end QatlibTests.ToeplitzSys16InverseStability
