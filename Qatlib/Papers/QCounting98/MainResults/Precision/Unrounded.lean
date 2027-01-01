/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Precision.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# On the printed low-count example a raw exact answer is impossible for every grid
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Precision

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.RoughFailure
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open scoped Classical

variable {N P t : ℕ} {v : ℝ}

/-- Even an arbitrarily chosen legal Fourier grid cannot give the exact
integer one at Step 6 before rounding on a sixteen-element domain. -/
theorem unrounded (z : Fin P) : result 16 z ≠ 1 := by
  intro h
  have hp : 0 < P := (Nat.zero_le _).trans_lt z.isLt
  let x := pi * sourceFold P z / P
  have hx : (16:ℝ)*sin x^2 = 1 := by
    simpa only [result, foldedEstimate, Nat.cast_ofNat, x] using h
  have hy : 2*cos (2*x) = 7/4 := by
    rw [Real.cos_two_mul_eq_one_sub]
    linarith
  apply no_turn _ hy hp
  rw [show (P:ℝ)*(2*x) = (sourceFold P z : ℝ) * (2*pi) by
    unfold x
    field_simp]
  exact Real.cos_nat_mul_two_pi _

/-- The obstruction holds on every actual final execution. The estimate
must be decoded to an integer for any positive exact-success guarantee. -/
theorem mass_zero (V : Preparation P) (U : Preparation 16) :
    chance (sample V U singletonInput) (fun z =>
      result 16 z = (sourceMarked singletonInput).card) = 0 := by
  apply sum_eq_zero
  intro z hz
  have he := (mem_filter.mp hz).2
  simp only [singleton_weight, Nat.cast_one] at he
  exact (unrounded z he).elim

end Qatlib.Papers.QCounting98.MainResults.Precision
