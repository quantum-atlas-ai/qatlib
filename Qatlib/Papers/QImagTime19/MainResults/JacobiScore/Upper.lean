/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiScore.Phase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Certify the trace score from the computed off-diagonal residual
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiScore

open Matrix Finset
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy (error entry)
open Qatlib.Papers.QImagTime19.MainResults.JacobiIteration (Frame Represents)
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {I : Type} [Fintype I] [DecidableEq I]
  {i j : I} {X Y : Matrix I I ℂ} {F : Frame I} {η : ℝ}

theorem unit_bound (U : Matrix.unitaryGroup I ℂ) (i j : I) : ‖U.val i j‖ ≤ 1 := by
  have hm : U.valᴴ * U.val = 1 := Unitary.star_mul_self_of_mem U.property
  have he := congrArg Complex.re (congrFun (congrFun hm j) j)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
    Complex.star_def,Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re,
    Matrix.one_apply_eq,Complex.one_re] at he
  have h := (single_le_sum (f := fun i => ‖U.val i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq he
  nlinarith [norm_nonneg (U.val i j)]

theorem test (U : Matrix.unitaryGroup I ℂ) (Y : Matrix I I ℂ) (i j : I) :
    (U.val i j * Y j i).re ≤
      (if i = j then ‖Y i i‖ else 0) + Real.sqrt (error Y) := by
  have h := (Complex.re_le_norm (U.val i j * Y j i)).trans_eq (norm_mul _ _)
  refine h.trans ((mul_le_of_le_one_left (norm_nonneg _) (unit_bound U i j)).trans ?_)
  by_cases he : i = j
  · simp [he,Real.sqrt_nonneg]
  rw [ite_eq_right he,zero_add]
  have hh := JacobiEnergy.single Y j i
  rw [entry,ite_eq_right (Ne.symm he)] at hh
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hh)

theorem bound (Y : Matrix I I ℂ) (U : Matrix.unitaryGroup I ℂ) :
    (U.val * Y).trace.re ≤ (∑ i, ‖Y i i‖) +
      (Fintype.card I:ℝ)^2 * Real.sqrt (error Y) := by
  calc
    _ = ∑ i, ∑ j, (U.val i j * Y j i).re := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
    _ ≤ ∑ i, ∑ j, ((if i = j then ‖Y i i‖ else 0) + Real.sqrt (error Y)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => test U Y i j
    _ = _ := by simp [sum_add_distrib,pow_two,mul_assoc]

theorem near (h : (Fintype.card I:ℝ)^2 * Real.sqrt (error Y) ≤ η) :
    Near Y (correct Y).value η := by
  intro U
  rw [diagonal_score]
  linarith only [bound Y U,h]

end Qatlib.Papers.QImagTime19.MainResults.JacobiScore
