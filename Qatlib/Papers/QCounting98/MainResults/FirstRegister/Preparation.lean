/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Boundary
public import Qatlib.Papers.QCounting98.MainResults.Known.Trial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A two-qubit preparation for testing the first-register convention
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.FirstRegister

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Papers.QCounting98.MainResults.Boundary

/-- A real Hadamard amplitude as a complex scalar. -/
def h : ℂ := (Real.sqrt 2 : ℂ) / 2

theorem conj_h : (starRingEnd ℂ) h = h := by simp [h, map_ofNat]

theorem square : h * h = 1 / 2 := by
  have hh : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold h
  linear_combination hh / 4

theorem h_ne : h ≠ 0 := by
  intro he
  have := square
  rw [he] at this
  norm_num at this

/-- The computational basis is ordered as 00, 01, 10, 11. -/
def vec (a b c d : ℂ) : QState (Bool × Bool)
  | (false, false) => a
  | (false, true) => b
  | (true, false) => c
  | (true, true) => d

/-- The initial column is `(1/2,h,1/2,0)`. A phase on first-register zero
also affects the second column `(h,0,-h,0)`. -/
def A : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  of fun i => match i with
    | (false, false) => vec (1/2) h (1/2) 0
    | (false, true) => vec h 0 (-h) 0
    | (true, false) => vec (1/2) (-h) (1/2) 0
    | (true, true) => vec 0 0 0 1

/-- The example is a legal unitary preparation with no measurements. -/
theorem unitary : A ∈ unitaryGroup (Bool × Bool) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  funext x y
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [Matrix.mul_apply, A, vec, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply,
      map_ofNat, conj_h, neg_mul, mul_neg, square]

/-- The member of the pair of measurements counted as success depends only
on the first register. -/
def marked : Finset (Bool × Bool) := Finset.univ.filter (fun i => i.1 = true)

theorem prepared :
    preparedAAState A (false, false) = vec (1/2) h (1/2) 0 := by
  funext i
  obtain ⟨i,j⟩ := i
  cases i <;> cases j <;>
    simp [preparedAAState, ApplyGate, Matrix.mulVec, dotProduct, A, vec,
      Qatlib.Foundations.PureStateMath.Ket]

/-- The initial success probability is strictly interior. -/
theorem initial : MeasureProb (preparedAAState A (false, false)) marked = 1/4 := by
  rw [prepared]
  norm_num [MeasureProb, BornProb, marked, Finset.sum_filter,
    Fintype.sum_prod_type, Fintype.sum_bool, vec]

end Qatlib.Papers.QCounting98.MainResults.FirstRegister
