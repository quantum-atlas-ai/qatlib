/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Regression Checks for Corrected Source Statements

Documents corrections to printed source statements: a rectangular odd-transform fixture, a support-vector instance where the printed error bound is unsatisfiable while the corrected bound is nonnegative, and the observation that a Simon-style diagonal constraint forces the offset to be zero.
-/
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlasSetterSourceCorrections
-- Def 6.1: the odd transform of an m-by-n matrix maps n coordinates to m.
def rectangularA : Matrix (Fin 2) (Fin 1) ℂ := fun i _ => if i = 0 then 1 else 2
noncomputable def oddOutput : Fin 2 → ℂ := rectangularA *ᵥ (fun _ => 1)
example : oddOutput 0 = 1 ∧ oddOutput 1 = 2 := by
  norm_num [oddOutput, rectangularA, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
-- Eq (12), m=n=1, X=0, gamma=1, y=-2: F=[0,1;1,1].
def svmF : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 1]
def svmSolution : Fin 2 → ℝ := ![-2, 0]
example : svmF *ᵥ svmSolution = ![0, -2] := by
  ext i
  fin_cases i <;> norm_num [svmF, svmSolution, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem svm_printed_bound_impossible :
    ¬ ∃ bHat : ℝ, |(-2 : ℝ) - bHat| ≤ (1/2 : ℝ) * (1 + (-2 : ℝ)) := by
  rintro ⟨bHat, h⟩
  have ha := abs_nonneg ((-2 : ℝ) - bHat)
  linarith
theorem svm_corrected_bound_nonnegative (ε b : ℝ) (hε : 0 ≤ ε) :
    0 ≤ ε * (1 + |b|) := mul_nonneg hε (by positivity)
#print axioms svm_printed_bound_impossible
theorem omitted_simon_diagonal_forces_zero (n : ℕ) {R : Type} (f : (Fin n → ZMod 2) → R)
    (a : Fin n → ZMod 2)
    (h : ∀ x y, f x = f y ↔ x + y = a) : a = 0 := by
  have hz := (h 0 0).mp rfl
  simpa using hz.symm
#print axioms omitted_simon_diagonal_forces_zero
end QatlasSetterSourceCorrections
