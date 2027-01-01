/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Arithmetic and gate budgets for a complete local matrix

For `d = 2^q` the selector uses at most `15 d³` operations for
elimination and `529 (q-1)` for the control parameters of each of
`d(d+1)/2` instructions. The latter term is zero at width zero and
one. The gate bound counts fixed templates and routing independently.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination

/-- Exact number of instructions issued by the triangular sweep. -/
def factorCount (q : ℕ) : ℕ := 2^q * (2^q+1) / 2

/-- Upper bound on all real parameter work given the entries of the
requested unitary. This excludes discrete list and index operations. -/
def workBound (q : ℕ) : ℕ := 15 * 8^q + 529*(q-1) * factorCount q

/-- Upper bound on single-qubit gates and CNOTs of the computed list. -/
def gateBound (q : ℕ) : ℕ := perInstruction q * factorCount q

private theorem factorCount_mono : Monotone factorCount := by
  intro p q h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact Nat.div_le_div_right (Nat.mul_le_mul hp (Nat.succ_le_succ hp))

theorem workBound_mono : Monotone workBound := by
  intro p q h
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)) (factorCount_mono h))

theorem gateBound_mono : Monotone gateBound := by
  intro p q h
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) (Nat.mul_le_mul_left _ h)) _)
    (factorCount_mono h)

/-- A bound quadratic in the width times the matrix size. -/
theorem gateBound_size (q : ℕ) : gateBound q ≤ (256*q^2 + 4*q + 6) * 4^q := by
  apply Nat.mul_le_mul_left
  have h : factorCount q ≤ 2^q * 2^q := Nat.div_le_of_le_mul (by
    have hp := Nat.two_pow_pos q
    nlinarith)
  rwa [← mul_pow, show (2:ℕ)*2 = 4 from rfl] at h

/-- Compatibility with the common local synthesis budget. -/
theorem gateBound_le (q : ℕ) : gateBound q ≤ gateBudget q := by
  apply (gateBound_size q).trans
  apply Nat.mul_le_mul_right
  linarith only [Nat.zero_le (q^3), Nat.zero_le (q^2), Nat.zero_le q]

/-- In terms of the matrix dimension `2^q`, the complete numerical
work is cubic. The constant also covers the two smallest widths. -/
theorem workBound_cubic (q : ℕ) : workBound q ≤ 98 * 8^q := by
  have hq : 4*(q-1) ≤ 2^q := by
    induction q with
    | zero => decide
    | succ q ih =>
      rw [pow_succ]
      have hp := Nat.two_pow_pos q
      match q with
      | 0 => decide
      | 1 => decide
      | k+2 => omega
  by_cases h : q < 2
  · have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have hp : 4 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ q by omega)
  have hf : 8 * factorCount q ≤ 5 * 4^q := by
    rw [show (4:ℕ) = 2*2 from rfl, mul_pow]
    have hn : factorCount q * 2 ≤ 2^q * (2^q+1) := Nat.div_mul_le_self _ _
    nlinarith only [hp, hn]
  have hm : 32 * ((q-1) * factorCount q) ≤ 5 * 8^q := by
    rw [show (8:ℕ) = 2*4 from rfl, mul_pow]
    linarith only [Nat.mul_le_mul hq hf]
  rw [workBound]
  linarith only [hm, Nat.zero_le (8^q)]

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
