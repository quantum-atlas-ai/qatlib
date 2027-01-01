/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiBlock.Pair
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Rows
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Off-diagonal energy and its relation to the whole Frobenius norm
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy

open Matrix Finset
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
  (twoLevelMatrix twoLevel_pair_unitary)

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
    {X Y : Matrix I I ℂ}

/-- Squared magnitude at an off-diagonal entry, zero on the diagonal. -/
def entry (X : Matrix I I ℂ) (i j : I) : ℝ := if i = j then 0 else ‖X i j‖^2

/-- Total squared off-diagonal error of the current two-sided diagonalization. -/
def error (X : Matrix I I ℂ) : ℝ := ∑ i, ∑ j, entry X i j

/-- Squared Frobenius norm, expressed by a trace to expose invariance. -/
def mass (X : Matrix I I ℂ) : ℝ := (Xᴴ * X).trace.re

omit [Fintype I] in
theorem entry_nonnegative (X : Matrix I I ℂ) (i j : I) : 0 ≤ entry X i j := by
  unfold entry
  split <;> positivity

theorem nonnegative (X : Matrix I I ℂ) : 0 ≤ error X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => entry_nonnegative _ _ _

theorem single (X : Matrix I I ℂ) (i j : I) : entry X i j ≤ error X :=
  (single_le_sum (f := entry X i) (fun _ _ => entry_nonnegative _ _ _) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, entry X i j)
      (fun _ _ => sum_nonneg fun _ _ => entry_nonnegative _ _ _) (mem_univ i))

omit [DecidableEq I] in
theorem total (X : Matrix I I ℂ) : mass X = ∑ i, ∑ j, ‖X i j‖^2 := by
  rw [mass,Matrix.trace,Complex.re_sum,Finset.sum_comm]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
    Complex.star_def,Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re]

theorem split (X : Matrix I I ℂ) : error X + ∑ i, ‖X i i‖^2 = mass X := by
  rw [error,←Finset.sum_add_distrib,total]
  apply sum_congr rfl
  intro i _
  have h : ∑ j, (if i = j then ‖X i j‖^2 else 0) = ‖X i i‖^2 := by simp
  rw [←h,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases he : i = j <;> simp [entry,he]

theorem invariant (X : Matrix I I ℂ) (L R : Matrix.unitaryGroup I ℂ) :
    mass (L.val * X * R.valᴴ) = mass X := by
  have hl : L.valᴴ * L.val = 1 := Unitary.star_mul_self_of_mem L.property
  have hr : R.valᴴ * R.val = 1 := Unitary.star_mul_self_of_mem R.property
  have h (Y : Matrix I I ℂ) : mass (L.val * Y) = mass Y := by
    rw [mass,mass,Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc L.valᴴ,
      hl,Matrix.one_mul]
  rw [Matrix.mul_assoc,h,mass,mass,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,←Matrix.mul_assoc Xᴴ,
    Matrix.trace_mul_comm,Matrix.mul_assoc,hr,Matrix.mul_one]

end Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy
