/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.PairedJumps
public import Qatlib.Papers.RepeatedLind23.MainResults.BathGibbs

@[expose] public section

/-!
# Two thermal labels in the truncated dynamics

The two individual imaginary parts cancel in the linear generator. In
the product of actual truncations their product survives.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Paired

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

theorem finite_temperature :
    Thermal.ground (Real.log 3) = 3/4 ∧
    Thermal.energy (-1/2) + (1/2 : ℂ) • (1 : Operator 2) = Thermal.lowerᴴ * Thermal.lower := by
  constructor
  · rw [Thermal.ground, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Thermal.energy, Thermal.lower, pauliZ,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Multiplier of a single pass through the two truncated channels. -/
def factor (a τ : ℝ) := (1 - τ) ^ 2 + (a * τ) ^ 2

/-- Actual Hamiltonians with the limiting interaction scaling. -/
def pair (a τ : ℝ) (i : Fin 2) := Thermal.limiting 0 (list a i) (-1/2) τ

/-- Independent normalized thermal preparations. -/
def reservoir (_ : Fin 2) := Thermal.state (3/4)

theorem physical (a t : ℝ) (n : ℕ) : pair a (t/n) =
    Thermal.baths generator.ham (list a) (fun _ => -1/2) t n := by
  funext i
  simp [pair,Thermal.baths,Thermal.joints,generator,Thermal.share,Thermal.limiting]

theorem step (a : ℝ) {τ : ℝ} (ht : 0 < τ) (z : ℂ) :
    secondStep (Thermal.limiting 0 (matrix a) (-1/2) τ) (Thermal.state (3/4)) τ
      (z • lowering) = ((1 - τ - (a : ℂ) * τ * Complex.I) * z) • lowering := by
  rw [Thermal.second_limiting _ _ _ _ _ ht, Thermal.generator, noise, dephase]
  simp only [Thermal.drift, Thermal.curvature, RIBudgets.commutator, Matrix.zero_mul,
    Matrix.mul_zero, sub_zero, smul_zero, Matrix.smul_mul, Matrix.mul_smul, lowering_left,
    lowering_right]
  module

theorem pass (a : ℝ) {τ : ℝ} (ht : 0 < τ) (z : ℂ) :
    secondPass (pair a τ) reservoir τ (z • lowering) =
    ((factor a τ : ℂ) * z) • lowering := by
  unfold secondPass
  simp only [List.ofFn_succ,List.ofFn_zero,List.foldl_cons,List.foldl_nil]
  change secondStep (Thermal.limiting 0 (matrix (-a)) (-1/2) τ) (Thermal.state (3/4)) τ
    (secondStep (Thermal.limiting 0 (matrix a) (-1/2) τ) (Thermal.state (3/4)) τ
      (z • lowering)) = _
  rw [step a ht, step (-a) ht]
  congr 1
  unfold factor
  push_cast
  linear_combination -((a : ℂ) * τ) ^ 2 * z * Complex.I_sq

theorem composite (a : ℝ) {τ : ℝ} (ht : 0 < τ) (n : ℕ) :
    (secondPass (pair a τ) reservoir τ)^[n] lowering =
    ((factor a τ ^ n : ℝ) : ℂ) • lowering := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pass a ht, pow_succ',Complex.ofReal_mul]

end Qatlib.Papers.RepeatedLind23.MainResults.Paired
