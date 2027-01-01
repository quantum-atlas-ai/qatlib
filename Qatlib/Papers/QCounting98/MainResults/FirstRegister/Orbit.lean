/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.FirstRegister.Iterate
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The literal amplification orbit has period three and never improves the success rate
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

/-- The actual prepared state. -/
def start := preparedAAState A (false, false)

/-- The only state other than the input and the all-zero vector label in
the orbit of the prepared column. -/
def third := vec (1/2) h (-(1/2)) 0

/-- One application of the printed iterate produces the unmarked zero label. -/
theorem step_start : ApplyGate Q start = Ket (false, false) := by
  rw [start, prepared, step, square]
  funext x
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> norm_num [vec, Qatlib.Foundations.PureStateMath.Ket]

theorem step_zero : ApplyGate Q (Ket (false, false)) = third := by
  have he : Ket (false, false) = vec 1 0 0 0 := by
    funext x
    obtain ⟨i,j⟩ := x
    cases i <;> cases j <;> simp [vec, Qatlib.Foundations.PureStateMath.Ket]
  rw [he, step]
  simp [third]

theorem step_third : ApplyGate Q third = start := by
  rw [third, step, square, start, prepared]
  norm_num

/-- The complete orbit has just these three states. -/
theorem orbit (m : ℕ) :
    let x := ApplyGate (Q ^ m) start
    x = start ∨ x = Ket (false, false) ∨ x = third := by
  induction m with
  | zero => exact Or.inl (by rw [pow_zero, applyGate_one])
  | succ m ih =>
    dsimp only at ih ⊢
    rw [pow_succ', applyGate_mul]
    rcases ih with he | he | he
    · exact Or.inr (Or.inl (by rw [he, step_start]))
    · exact Or.inr (Or.inr (by rw [he, step_zero]))
    · exact Or.inl (by rw [he, step_third])

/-- No number of literal iterations can increase the success probability. -/
theorem never_improves (m : ℕ) : MeasureProb (ApplyGate (Q ^ m) start) marked ≤ 1/4 := by
  rcases orbit m with he | he | he
  · rw [he]
    exact initial.le
  · rw [he]
    norm_num [MeasureProb, BornProb, marked, Finset.sum_filter,
      Fintype.sum_prod_type, Fintype.sum_bool, Qatlib.Foundations.PureStateMath.Ket]
  · rw [he]
    norm_num [MeasureProb, BornProb, marked, Finset.sum_filter,
      Fintype.sum_prod_type, Fintype.sum_bool, third, vec]

end Qatlib.Papers.QCounting98.MainResults.FirstRegister
