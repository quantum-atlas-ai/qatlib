/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiIteration.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit batch count for a prescribed additive objective tolerance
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

/-- A simultaneous allowance for D² entries on a space of dimension D=2^q. -/
def batches (q l : ℕ) := 4 + q*4 + l*2

theorem precision (q l : ℕ) (e : I ≃ Fin (2^q)) (x : I) {X : Matrix I I ℂ}
    (hx : X.traceNorm ≤ 4) :
    let Y := (execute e x X (batches q l)).value.current
    (Fintype.card I : ℝ)^2 * Real.sqrt (error Y) ≤ 1 / 2^l := by
  intro Y
  have he : 2^batches q l * error Y ≤ 16 :=
    (execution_error e x X (batches q l)).trans (initial_four hx)
  rw [batches,pow_add,pow_add,pow_mul,pow_mul] at he
  have hd := (Fintype.card_congr e).trans (Fintype.card_fin _)
  rw [hd,Nat.cast_pow,Nat.cast_ofNat,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (JacobiEnergy.nonnegative _)]
  linarith only [he]

end Qatlib.Papers.QImagTime19.MainResults.JacobiIteration
