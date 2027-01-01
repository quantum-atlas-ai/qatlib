/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiSolver.Solve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single-exponential global envelope for finite Jacobi charges
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiSolver

open Matrix Finset
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy (error entry)
open Qatlib.Papers.QImagTime19.MainResults.JacobiIteration (Frame Represents)
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {I : Type} [Fintype I] [DecidableEq I]
  {i j : I} {X Y : Matrix I I ℂ} {F : Frame I} {η : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.JacobiIteration
  (batches execute execution_cost execution_basis precision)
open Qatlib.Papers.QImagTime19.MainResults.JacobiScore
  (finish finish_work finish_score)

variable {q l : ℕ}

private theorem dominate {a : ℕ} (ha : a ≤ 5) (q l : ℕ) :
    ((2:ℕ)^q)^a ≤ 2^(5*(q+l)) := by
  rw [←pow_mul,mul_comm q]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul ha (Nat.le_add_right _ _))

private theorem iterations (q l : ℕ) :
    batches q l * (320*(2^q)^4) ≤ 1280*2^(5*(q+l)) := by
  have hh : batches q l ≤ 4*2^(q+l) := by
    have hp : q+l+1 ≤ 2^(q+l) := Nat.lt_two_pow_self
    unfold batches
    omega
  calc
    _ ≤ 4*2^(q+l) * (320*(2^(q+l))^4) :=
      Nat.mul_le_mul hh (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right q l)) 4))
    _ = _ := by rw [mul_comm 5,pow_mul]; ring

theorem exponential (q l : ℕ) : charge q l ≤ 1305 * 2^(5*(q+l)) := by
  have h₁ := dominate (by decide : 1 ≤ 5) q l
  rw [pow_one] at h₁
  unfold charge
  linarith only [iterations q l,h₁,dominate (by decide : 2 ≤ 5) q l,
    dominate (by decide : 3 ≤ 5) q l]

end Qatlib.Papers.QImagTime19.MainResults.JacobiSolver
