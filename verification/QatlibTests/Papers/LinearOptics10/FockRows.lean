/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.FockModel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # A literal orientation error in the historical Fock/permanent bridge

The old unrestricted Theorem23 identity reads U[S,T] on the left but the
coefficient sum reads entries with input T as rows. An actual one-photon
instance has left side one and right side zero. This refutes that historical
model statement; it does not refute the fixed paper's unitary equivalence.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
namespace QatlibTests.Papers.LinearOptics10.FockRows
open Qatlib.Papers.LinearOptics10.StockmeyerSrc
open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib.Papers.LinearOptics10.StockmeyerSrc.FockModel

/-- An actual occupation with the single photon in the first mode. -/
def firstMode : FockOccupation 2 1 := ⟨![1,0], by decide⟩

/-- An actual occupation with the single photon in the second mode. -/
def secondMode : FockOccupation 2 1 := ⟨![0,1], by decide⟩

/-- A concrete matrix distinguishing the two mode orientations in the old unrestricted target. -/
def upper : Matrix (Fin 2) (Fin 2) ℂ := ![![0,1],![0,0]]

/-- The actual occupation row list picks the first mode. -/
theorem pickFirst : occPick firstMode 0 = 0 := by rfl

/-- The actual occupation row list picks the second mode. -/
theorem pickSecond : occPick secondMode 0 = 1 := by rfl

/-- The historical coefficient formula is zero because it reads the zero second row. -/
theorem coefficientZero (S : FockOccupation 2 1) : polyActGenCoeff upper secondMode S = 0 := by
  unfold polyActGenCoeff
  apply Finset.sum_eq_zero
  intro f _
  split_ifs
  · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rw [pickSecond]
    change ![0,0] (f 0) = 0
    generalize f 0 = j
    fin_cases j <;> rfl
  · rfl

/-- The historical left permanent reads the nonzero first-row/second-column entry. -/
theorem permanentOne : Matrix.permanent (fockSubmatrix upper firstMode secondMode) = 1 := by
  have hM : fockSubmatrix upper firstMode secondMode = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [fockSubmatrix, pickFirst, pickSecond, upper]
  rw [hM]
  simp

/-- The same actual input has zero coefficient-pairing value on the historical right side. -/
theorem innerZero : fockInner (basisCoeff firstMode) (polyActGenCoeff upper secondMode) = 0 := by
  simp [fockInner, coefficientZero]

/-- The complete literal old-model equality fails on this valid finite-dimensional input. -/
theorem orientationGap : Matrix.permanent (fockSubmatrix upper firstMode secondMode) ≠
    fockInner (basisCoeff firstMode) (polyActGenCoeff upper secondMode) := by
  rw [permanentOne, innerZero]
  norm_num

/-- The complete historical target, retaining its unrestricted matrix and dimension premise. -/
def originalTarget : Prop := ∀ (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ), n ≤ m →
  ∀ S T : FockOccupation m n, Matrix.permanent (fockSubmatrix U S T) =
    fockInner (basisCoeff S) (polyActGenCoeff U T)

/-- The exact historical universal statement is refuted by the valid one-photon instance. -/
theorem legacyRefuted : ¬originalTarget := by
  intro h
  exact orientationGap (h 2 1 upper (by decide) firstMode secondMode)

end QatlibTests.Papers.LinearOptics10.FockRows
