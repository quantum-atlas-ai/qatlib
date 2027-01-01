/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Rotation
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Updating two rows without a dense matrix product

A rotation changes exactly two stored rows and a phase correction
changes one. The arithmetic follows the complex product convention
of the real QITE solver. Copying the other entries needs no arithmetic.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Two complex products and one complex sum, with six real operations
per product and two per sum. -/
def combine (a x b y : ℂ) : Run ℂ := ⟨a*x + b*y, 6+6+2⟩

/-- Compute the two output rows once, then replace the rows at the
chosen basis addresses. -/
def rows (x y : I) (B : Matrix Bool Bool ℂ) (U : Matrix I I ℂ) :
    Run (Matrix I I ℂ) :=
  let R := tabulate fun i => tabulate fun j =>
    combine (B i false) (U x j) (B i true) (U y j)
  ⟨Matrix.of fun i j => if i = x then R.value false j else
      if i = y then R.value true j else U i j, R.work⟩

theorem rows_work (x y : I) (B : Matrix Bool Bool ℂ) (U : Matrix I I ℂ) :
    (rows x y B U).work = 28 * Fintype.card I := by
  simp [rows, tabulate, combine]
  ring

/-- Entrywise evaluation agrees with the actual two-level unitary
acting on the left. No unitarity assumption on the input is needed. -/
theorem rows_value {x y : I} (h : x ≠ y) (B : Matrix Bool Bool ℂ) (U : Matrix I I ℂ) :
    (rows x y B U).value = twoLevelMatrix (.pair x y B) * U := by
  ext i j
  exact (twoLevel_pair_mulVec x y B h (fun z => U z j) i).symm

theorem rows_zero {x y : I} (h : x ≠ y) (U : Matrix I I ℂ) :
    let B := (rotation (U x x) (U y x)).value
    (rows x y B U).value y x = 0 := by
  dsimp only [rows, Matrix.of_apply]
  rw [ite_eq_right h.symm, ite_eq_left rfl]
  exact (rotation_correct _ _).2

theorem rows_outside {x y z : I} (hx : z ≠ x) (hy : z ≠ y)
    (B : Matrix Bool Bool ℂ) (U : Matrix I I ℂ) :
    (rows x y B U).value z = U z := by
  funext j
  simp only [rows, Matrix.of_apply, ite_eq_right hx, ite_eq_right hy]

/-- Use the conjugate of the current diagonal entry to correct one
row. One real sign change is followed by a complex product per entry. -/
def phaseRow (x : I) (U : Matrix I I ℂ) : Run (Matrix I I ℂ) :=
  (⟨star (U x x),1⟩ : Run ℂ).bind fun z =>
    let R := tabulate fun j => (⟨z * U x j, 6⟩ : Run ℂ)
    ⟨Matrix.of fun i j => if i = x then R.value j else U i j, R.work⟩

theorem phaseRow_work (x : I) (U : Matrix I I ℂ) :
    (phaseRow x U).work = 1 + 6 * Fintype.card I := by
  simp [phaseRow, Run.bind, tabulate, mul_comm]

theorem phaseRow_value (x : I) (U : Matrix I I ℂ) :
    (phaseRow x U).value = twoLevelMatrix (.phase x (star (U x x))) * U := by
  ext i j
  have h := twoLevel_phase_mulVec x (star (U x x)) (fun z => U z j) i
  by_cases he : i = x
  · subst i
    exact h.symm
  · have h₁ : (phaseRow x U).value i j = U i j := by
      simp only [phaseRow, Run.bind, Matrix.of_apply, ite_eq_right he]
    rw [h₁]
    exact (h.trans (ite_eq_right he)).symm

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
