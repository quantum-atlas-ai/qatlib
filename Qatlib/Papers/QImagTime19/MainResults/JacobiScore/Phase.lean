/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiIteration.Precision
public import Qatlib.Papers.QImagTime19.MainResults.PulseTolerance.Score
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Read out the diagonal phases without division at zero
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

/-- The phase of the conjugate, with the identity at zero. The charge
includes a three-operation squared magnitude, square root, one test,
conjugation and two real divisions. -/
def phase (z : ℂ) : Run ℂ :=
  (Givens.square z).bind fun y =>
  (⟨Real.sqrt y,1⟩ : Run ℝ).bind fun r =>
    if r = 0 then ⟨1,1⟩ else ⟨conj z / (r:ℂ),4⟩

theorem phase_value (z : ℂ) :
    (phase z).value = if ‖z‖ = 0 then 1 else conj z / (‖z‖:ℂ) := by
  have he : (Givens.square z).value = ‖z‖^2 := by rw [Complex.sq_norm]; rfl
  simp only [phase,Run.bind,he,Real.sqrt_sq (norm_nonneg _)]
  split <;> rfl

theorem phase_cost (z : ℂ) : (phase z).work ≤ 8 := by
  simp only [phase,Run.bind]
  split <;> norm_num [Givens.square]

theorem modulus (z : ℂ) : ‖(phase z).value‖ = 1 := by
  rw [phase_value]
  split
  · exact norm_one
  next h => simp [h]

theorem positive (z : ℂ) : (phase z).value * z = (‖z‖:ℂ) := by
  by_cases h : ‖z‖ = 0
  · have hz := norm_eq_zero.mp h
    simp [hz]
  rw [phase_value,ite_eq_right h,div_mul_eq_mul_div,Complex.conj_mul',pow_two,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr h)]

theorem unitary (Y : Matrix I I ℂ) :
    diagonal (fun i => (phase (Y i i)).value) ∈ unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_diagonal,Complex.conj_mul',modulus]
  simp [Matrix.mul_diagonal,h]

/-- One phase call per diagonal entry. -/
def correct (Y : Matrix I I ℂ) : Run (Matrix.unitaryGroup I ℂ) :=
  ⟨⟨_,unitary Y⟩,∑ i, (phase (Y i i)).work⟩

theorem correct_cost (Y : Matrix I I ℂ) : (correct Y).work ≤ Fintype.card I * 8 := by
  calc
    _ ≤ ∑ _i : I, (8:ℕ) := sum_le_sum fun i _ => phase_cost _
    _ = _ := by simp

theorem diagonal_score (Y : Matrix I I ℂ) :
    ((correct Y).value.val * Y).trace.re = ∑ i, ‖Y i i‖ := by
  simp only [correct,Matrix.trace,Complex.re_sum,Matrix.diag_apply,
    Matrix.diagonal_mul,positive,Complex.ofReal_re]

end Qatlib.Papers.QImagTime19.MainResults.JacobiScore
