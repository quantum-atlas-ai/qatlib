/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiIteration.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Halving the off-diagonal error with a fixed batch of pivot scans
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

/-- Apply the indicated number of two-sided updates. -/
def steps (F : Frame I) : ℕ → Run (Frame I)
  | 0 => ⟨F,0⟩
  | n+1 => (steps F n).bind (advance e x)

theorem steps_work (F : Frame I) (n : ℕ) :
    (steps e x F n).work ≤ n*(320*D^2) := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    rw [steps,Run.bind,Nat.succ_mul]
    exact Nat.add_le_add ih (advance_work _ _ _)

theorem steps_preserve {F : Frame I} {X : Matrix I I ℂ} (hf : Represents X F) (n : ℕ) :
    Represents X (steps e x F n).value := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [steps,advance,Run.bind]
    let Y := (steps e x F n).value
    exact move_preserves ih (scan Y.current (pairs e) (x,x)).value

theorem batch (F : Frame I) (n : ℕ) :
    ((D:ℝ)^2+n)*error (steps e x F n).value.current ≤ (D:ℝ)^2 * error F.current := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    simp only [steps,advance,Run.bind]
    let Y := (steps e x F n).value
    let X := (advance e x Y).value
    have hc : (D:ℝ)^2 * error X.current + error Y.current ≤ (D:ℝ)^2 * error Y.current :=
      contract e x Y
    have hd : 0 < (D:ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (e x).isLt)
    have hm : error X.current ≤ error Y.current := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (D:ℝ)^2)
      exact (le_add_of_nonneg_right (JacobiEnergy.nonnegative _)).trans hc
    change ((D:ℝ)^2+n)*error Y.current ≤ _ at ih
    change ((D:ℝ)^2+↑(n+1:ℕ))*error X.current ≤ _
    rw [Nat.cast_succ]
    linarith only [ih,hc,hm,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]

theorem half (F : Frame I) :
    2*error (steps e x F (D^2)).value.current ≤ error F.current := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (e x).isLt)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (D:ℝ)^2)
  have h := batch e x F (D^2)
  rw [Nat.cast_pow] at h
  linarith only [h]

end Qatlib.Papers.QImagTime19.MainResults.JacobiIteration
