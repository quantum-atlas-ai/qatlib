/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiIteration.Batch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A deterministic sequence of batches with geometric convergence
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiIteration

open Matrix
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy (error entry scan pairs embed block)

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {D : ℕ}

variable (e : I ≃ Fin D) (x : I)

/-- Counts batches of D² scans. No error-dependent criterion for
early stopping is needed. -/
def execute (X : Matrix I I ℂ) : ℕ → Run (Frame I)
  | 0 => ⟨initial X,0⟩
  | b+1 => (execute X b).bind fun F => steps e x F (D^2)

theorem execution_cost (X : Matrix I I ℂ) (b : ℕ) :
    (execute e x X b).work ≤ b*(320*D^4) := by
  induction b with
  | zero => simp [execute]
  | succ b ih =>
    rw [execute,Run.bind,Nat.succ_mul]
    exact Nat.add_le_add ih ((steps_work e x _ _).trans_eq (by ring))

theorem execution_basis (X : Matrix I I ℂ) (b : ℕ) :
    Represents X (execute e x X b).value := by
  induction b with
  | zero => exact start X
  | succ b ih =>
    simp only [execute,Run.bind]
    exact steps_preserve e x ih (D^2)

theorem execution_error (X : Matrix I I ℂ) (b : ℕ) :
    2^b * error (execute e x X b).value.current ≤ error X := by
  induction b with
  | zero => simp [execute,initial]
  | succ b ih =>
    rw [execute,Run.bind,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (half e x (execute e x X b).value) (by positivity)).trans ih

end Qatlib.Papers.QImagTime19.MainResults.JacobiIteration
