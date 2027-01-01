/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PauliWords
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pauli products for the symmetrized Gram matrix

The products in Eq. (11) of [QImagTime19] are observables on the same
sites as the two generators. This file establishes their phases and
trace pairing, keeping the number of generators separate from the
number of Pauli expectations needed for the matrix entries.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PauliProducts

open Matrix PauliWords
open Qatlib.Foundations.PureStateMath.QubitPauli

variable {d : ℕ}

/-- The letter of a product after extracting its phase. -/
def letter : Matrix (Fin 4) (Fin 4) (Fin 4) :=
  !![0,1,2,3; 1,0,3,2; 2,3,0,1; 3,2,1,0]

/-- The exponent of i in an ordered product of two letters. -/
def turns : Matrix (Fin 4) (Fin 4) ℕ :=
  !![0,0,0,0; 0,0,1,3; 0,3,0,1; 0,1,3,0]

/-- Pointwise product labels, before the overall scalar phase is applied. -/
def combine (v w : Word d) : Word d := fun i => letter (v i) (w i)

/-- Overall phase exponent, with no need to reduce it modulo four. -/
def angle (v w : Word d) : ℕ := ∑ i, turns (v i) (w i)

/-- Single-site Pauli multiplication, including the orientation of the phase. -/
theorem letter_mul (i j : Fin 4) :
    pauliMatrix i * pauliMatrix j = Complex.I ^ turns i j • pauliMatrix (letter i j) := by
  fin_cases i <;> fin_cases j <;> norm_num [letter, turns, pauliMatrix, Complex.I_pow_three]
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [pauliX,pauliY,pauliZ,Matrix.mul_apply,Fin.sum_univ_two]

private theorem entry (v w : Word d) (x y : Basis d) :
    (op v * op w) x y =
      ∏ i, (pauliMatrix (v i) * pauliMatrix (w i)) (x i) (y i) := by
  simp only [Matrix.mul_apply, op, Matrix.of_apply, Finset.prod_mul_distrib, Fintype.prod_sum]

/-- Ordered products of full register matrices give the computed word and phase. -/
theorem word_mul (v w : Word d) :
    op v * op w = Complex.I ^ angle v w • op (combine v w) := by
  ext x y
  rw [entry]
  simp only [letter_mul, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, op, Matrix.of_apply, combine, angle]

/-- The all-zero Pauli word acts as the identity. -/
theorem zero_word (d : ℕ) : op (0 : Word d) = 1 := by
  ext x y
  simp only [op, Matrix.of_apply, pauliMatrix, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Every Pauli word is its own inverse. -/
theorem square (w : Word d) : op w * op w = 1 := by
  have hl (i : Fin 4) : letter i i = 0 ∧ turns i i = 0 := by
    fin_cases i <;> decide
  have hm : combine w w = 0 := funext fun _ => (hl _).1
  rw [word_mul, hm, zero_word]
  simp [angle, fun i => (hl i).2]

private theorem letter_trace (a b : Fin 4) :
    (pauliMatrix a * pauliMatrix b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      pauliMatrix, pauliX, pauliY, pauliZ, Matrix.one_apply]

/-- Distinct words are orthogonal for the trace pairing. -/
theorem pairing (v w : Word d) :
    (op v * op w).trace = if v = w then (2:ℂ)^d else 0 := by
  have he : (op v * op w).trace =
      ∏ i, (pauliMatrix (v i) * pauliMatrix (w i)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, entry, Fintype.prod_sum]
  rw [he]
  simp only [letter_trace]
  by_cases h : v = w
  · subst w
    simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The trace of a nonidentity word is zero. -/
theorem traceless {v : Word d} (h : v ≠ 0) : (op v).trace = 0 := by
  simpa [zero_word,h] using pairing v 0

end Qatlib.Papers.QImagTime19.MainResults.PauliProducts
