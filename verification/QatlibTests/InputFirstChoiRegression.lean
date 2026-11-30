/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.ChannelTheory.ChoiKraus
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Input-First Choi Matrix Regression

Theorems check the input-first Choi construction on literal Kraus families: non-square matrices pin the index order and conjugation signs, complete positivity holds without assuming trace preservation, the constructor recovers every native channel, and the zero-dimensional and empty-to-empty branches stay genuinely trace preserving.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.InputFirstChoiRegression

open Qatlib.Foundations.ChannelTheory.ChoiKraus
open scoped ComplexOrder MatrixOrder

/-- Literal constructor consumer: positivity, trace preservation, original
Choi entries, and every raw output entry belong to the same native channel. -/
theorem full_literal {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (J : Matrix (A × B) (A × B) ℂ) (hpos : J.PosSemidef) (htrace : J.traceRight = 1) :
    let f := channel J hpos htrace
    f.map.IsCompletelyPositive ∧ f.map.IsTracePreserving ∧ matrix f.map = J ∧
      ∀ (X : Matrix A A ℂ) (b b' : B),
        f.map X b b' = ∑ a : A, ∑ a' : A, X a a' * J (a, b) (a', b') := by
  exact ⟨(channel J hpos htrace).cp, (channel J hpos htrace).TP,
    matrix_linearMap J, linearMap_apply J⟩

/-- A non-square complex Kraus matrix tests both index order and conjugation. -/
def phaseColumn : Matrix (Fin 2) (Fin 1) ℂ := fun i _ => if i = 0 then 1 else Complex.I

/-- The upper-right Choi entry is negative imaginary; a transpose changes it. -/
theorem phase_upper :
    matrix (MatrixMap.conj phaseColumn) (0, 0) (0, 1) = -Complex.I := by
  norm_num [matrix, MatrixMap.conj, phaseColumn, Matrix.mul_apply,
    Matrix.single, Matrix.conjTranspose_apply]
  decide +kernel

/-- The conjugate lower-left entry has the opposite sign. -/
theorem phase_lower :
    matrix (MatrixMap.conj phaseColumn) (0, 1) (0, 0) = Complex.I := by
  norm_num [matrix, MatrixMap.conj, phaseColumn, Matrix.mul_apply,
    Matrix.single, Matrix.conjTranspose_apply]

/-- The non-square example is completely positive without assuming trace preservation. -/
theorem phase_positive : (matrix (MatrixMap.conj phaseColumn)).PosSemidef :=
  (posSemidef_iff _).mpr (MatrixMap.conj_isCompletelyPositive phaseColumn)

/-- The same constructor recovers any native channel on all complex matrices. -/
theorem raw_recovery {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (f : CPTPMap A B) (X : Matrix A A ℂ) :
    (channel (matrix f.map) ((posSemidef_iff _).mpr f.cp)
      ((traceRight_eq_one_iff _).mpr f.TP)).map X = f.map X := by
  rw [channel_matrix]

/-- The empty-to-empty Choi matrix satisfies the genuine TP condition. -/
theorem empty_trace : (0 : Matrix (Fin 0 × Fin 0) (Fin 0 × Fin 0) ℂ).traceRight = 1 := by
  ext i
  exact Fin.elim0 i

/-- The zero-dimensional constructor still gives a native CPTP channel. -/
theorem empty_constructor :
    (channel (0 : Matrix (Fin 0 × Fin 0) (Fin 0 × Fin 0) ℂ)
      Matrix.PosSemidef.zero empty_trace).map.IsTracePreserving :=
  (channel _ Matrix.PosSemidef.zero empty_trace).TP

/-- Nonempty input cannot be trace-preservingly discarded into the zero space. -/
theorem no_nonempty_to_empty (f : CPTPMap (Fin 1) (Fin 0)) : False := by
  have h := f.TP (1 : Matrix (Fin 1) (Fin 1) ℂ)
  norm_num [Matrix.trace] at h

end QatlibTests.InputFirstChoiRegression

end
