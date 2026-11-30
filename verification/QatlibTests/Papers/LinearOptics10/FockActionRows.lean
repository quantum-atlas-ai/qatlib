/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.FockNormalize
public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.FockAction
public import Mathlib.Tactic.FinCases

@[expose] public section


/-! # The actual old dagger bridge distinguishes row and column conventions

The historical coefficient vector uses the first row of a mode matrix in
the one-photon sector, whereas V dagger W uses its first column. A genuine
matrix with zero first row and nonzero first column refutes the complete
old unrestricted Corollary22. Normalization and inverse-action components
remain independently proved; no false bridge is used as a premise.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Matrix ComplexConjugate
namespace QatlibTests.Papers.LinearOptics10.FockActionRows
open Qatlib.Papers.LinearOptics10.StockmeyerSrc
open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib.Papers.LinearOptics10.StockmeyerSrc

/-- The actual normalized physical identity amplitude is one in every particle sector. -/
theorem identityAmp {m n : ℕ} (S : FockOccupation m n) :
    FockModel.fockAmplitude (1 : Matrix (Fin m) (Fin m) ℂ) S S = 1 := by
  unfold FockModel.fockAmplitude
  rw [FockAction.phiIdentity]
  exact FockNormalize.stateNorm S

/-- A genuine matrix with zero first row and nonzero first column. -/
def lower : Matrix (Fin 2) (Fin 2) ℂ := ![![0,0],![1,0]]

/-- Every entry in its actual first row is zero. -/
theorem firstRowZero (j : Fin 2) : lower 0 j = 0 := by
  fin_cases j <;> rfl

/-- The historical one-photon coefficient vector is zero on every actual occupation. -/
theorem coeffZero (S : FockOccupation 2 1) :
    polyActCoeffVec lower 1 (by decide) S = 0 := by
  unfold polyActCoeffVec polyActCoeff
  apply Finset.sum_eq_zero
  intro f _
  split_ifs
  · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    exact firstRowZero (f 0)
  · rfl

/-- The genuine weighted pairing of those two zero coefficient vectors is zero. -/
theorem innerZero :
    fockInner (polyActCoeffVec lower 1 (by decide)) (polyActCoeffVec lower 1 (by decide)) = 0 := by
  simp only [fockInner, coeffZero, map_zero, zero_mul, Finset.sum_const_zero]

/-- The actual first-column Gram permanent on the same matrices is one. -/
theorem gramOne : Matrix.permanent (topLeft (lowerᴴ*lower) 1 (by decide)) = 1 := by
  rw [Matrix.permanent_eq_elem_of_subsingleton _ 0]
  change (∑ j : Fin 2, star (lower j 0) * lower j 0) = 1
  norm_num [lower, Fin.sum_univ_succ]

/-- The full original dagger/permanent target retains every unrestricted matrix and size premise. -/
def OriginalDagger : Prop := ∀ {m n : ℕ} (V W : Matrix (Fin m) (Fin m) ℂ) (h : n ≤ m),
  Matrix.permanent (topLeft (Vᴴ*W) n h) =
    fockInner (polyActCoeffVec V n h) (polyActCoeffVec W n h)

/-- The complete historical target is false on the valid m2,n1 lower-matrix instance. -/
theorem daggerRejected : ¬OriginalDagger := by
  intro h
  have hg := h lower lower (by decide : 1 ≤ 2)
  rw [gramOne, innerZero] at hg
  norm_num at hg

end QatlibTests.Papers.LinearOptics10.FockActionRows
