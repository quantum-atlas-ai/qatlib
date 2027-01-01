/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentMoment

@[expose] public section

/-!
# The actual and truncated maps on the same coherence

Each iterate uses the same initial bath state, with the Hamiltonian
scaled at the single-step time as in Eq. (17).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

private theorem trig {τ : ℝ} (hτ : 0 < τ) :
    (Real.cos (angle τ) : ℂ) ^ 2 + (sinc τ : ℂ) ^ 2 * (angle τ : ℂ) ^ 2 = 1 := by
  have hp := (angle_pos hτ).ne'
  have hr : Real.cos (angle τ) ^ 2 + sinc τ ^ 2 * angle τ ^ 2 = 1 := by
    rw [sinc, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hp), Real.cos_sq_add_sin_sq]
  exact_mod_cast hr

/-- Exact formula in Eq. (5) with the nonlinear coupling of Eq. (17). -/
theorem step_exact {τ : ℝ} (hτ : 0 < τ) (X : Operator 2) :
    riStepFromHamiltonian (model τ) bath τ X = X + (sinc τ : ℂ) ^ 2 • increment τ X := by
  have hs : star ((sinc τ : ℂ) * Complex.I) = -((sinc τ : ℂ) * Complex.I) := by simp
  have hc : star (Real.cos (angle τ) : ℂ) = (Real.cos (angle τ) : ℂ) := by simp [-Complex.ofReal_cos]
  unfold riStepFromHamiltonian riStepMap
  rw [joint hτ, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (scaled_hermitian τ).eq, hs, hc]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.traceRight_sub, Matrix.traceRight_smul, discard_tensor, bath_density.2,
    one_smul, sandwich hτ.le, first_vanishes]
  have ha := trig hτ
  conv_rhs => lhs; rw [← one_smul ℂ X, ← ha]
  have hi : (Complex.I ^ 2 + 1) •
      ((sinc τ : ℂ) ^ 2 • ((angle τ : ℂ) ^ 2 • X + increment τ X)) = 0 := by
    simp [Complex.I_sq]
  conv_rhs => rw [← sub_zero (_ + _), ← hi]
  module

theorem increment_smul (τ : ℝ) (z : ℂ) (X : Operator 2) :
    increment τ (z • X) = z • increment τ X := by
  simp only [increment, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_add,
    smul_smul, mul_comm]

theorem increment_lowering (τ : ℝ) :
    increment τ lowering = (secondFactor τ - 1) • lowering := by
  unfold increment secondFactor
  rw [lowering_left, lowering_right]
  push_cast
  module

theorem step_lowering {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    riStepFromHamiltonian (model τ) bath τ (z • lowering) = (factor τ * z) • lowering := by
  rw [step_exact hτ, increment_smul, increment_lowering]
  unfold factor secondFactor
  push_cast
  module

theorem second_lowering {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    secondStep (model τ) bath τ (z • lowering) = (secondFactor τ * z) • lowering := by
  rw [second_exact hτ, increment_smul, increment_lowering]
  module

private theorem iterate (f : Operator 2 → Operator 2) (a : ℂ)
    (h : ∀ z : ℂ, f (z • lowering) = (a * z) • lowering) (n : ℕ) :
    f^[n] lowering = a ^ n • lowering := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, h, pow_succ']

/-- The full composition of Eq. (14) for the single bath qubit. -/
theorem composite_lowering {t : ℝ} {n : ℕ} (h : 0 < t / n) :
    riComposite (m := 1) (fun _ => model (t / n)) (fun _ => bath) t n lowering =
      factor (t / n) ^ n • lowering := by
  unfold riComposite riPass
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
  exact iterate _ _ (step_lowering h) n

theorem truncated_lowering {t : ℝ} {n : ℕ} (h : 0 < t / n) :
    secondComposite (m := 1) (fun _ => model (t / n)) (fun _ => bath) t n lowering =
      secondFactor (t / n) ^ n • lowering := by
  unfold secondComposite secondPass
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
  exact iterate _ _ (second_lowering h) n

end Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
