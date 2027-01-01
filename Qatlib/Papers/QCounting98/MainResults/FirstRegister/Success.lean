/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.FirstRegister.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Known-probability amplification separates the two conventions at one iterate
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
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Papers.QCounting98.MainResults.Known
open Real (pi sin)

theorem depth : groverIterations (pi / 6) = 1 := by
  rw [groverIterations, show pi / (4 * (pi / 6)) = 3 / 2 by
    have hp := Real.pi_pos
    field_simp
    norm_num]
  exact (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)

/-- The complete preparation is the same in both runs. The printed
first-register test yields zero success instead of one at the prescribed
depth. The rank-one test gives the predicted unit success. -/
theorem separation :
    let θ := pi/6
    let m := groverIterations θ
    MeasureProb start marked = 1/4 ∧ MeasureProb start marked = sin θ ^ 2 ∧
      MeasureProb (ApplyGate (Q ^ m) start) marked = 0 ∧
      sin ((2*(m : ℝ)+1)*θ) ^ 2 = 1 ∧
      success A (false,false) marked θ = 1 := by
  have ha : MeasureProb start marked = sin (pi/6) ^ 2 := by
    rw [start, initial, Real.sin_pi_div_six]
    norm_num
  have hw : sin ((2*(groverIterations (pi/6) : ℝ)+1)*(pi/6)) ^ 2 = 1 := by
    rw [depth, Nat.cast_one, show (2*1+1)*(pi/6) = pi/2 by ring, Real.sin_pi_div_two]
    norm_num
  refine ⟨initial, ha, ?_, hw, ?_⟩
  · rw [depth, pow_one, step_start]
    norm_num [MeasureProb, BornProb, marked, Finset.sum_filter,
      Fintype.sum_prod_type, Fintype.sum_bool, Qatlib.Foundations.PureStateMath.Ket]
  exact (actual_success A unitary (false,false) marked
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ha).trans hw

end Qatlib.Papers.QCounting98.MainResults.FirstRegister
