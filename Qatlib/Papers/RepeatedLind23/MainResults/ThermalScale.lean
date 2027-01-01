/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalComparison

@[expose] public section

/-!
# Step-independent constants for the limiting coupling

The cubic free-times-interaction contribution is retained, as is the
order-dependent product correction from distinct collisions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {D : ℕ}

/-- A one-step constant independent of the number of repetitions. -/
def tailRate (H V : Operator D) (ω : ℝ) :=
  size H V ω 1 ^ 4 / 24 + ‖free H ω‖ * size H V ω 1 ^ 2

theorem tailRate_nonneg (H V : Operator D) (ω : ℝ) : 0 ≤ tailRate H V ω := by
  unfold tailRate
  positivity

theorem limiting_bias (H V : Operator D) {τ : ℝ} (ht : 0 < τ) :
    bias H V (Real.sqrt τ)⁻¹ τ = τ ^ 2 * (2 * ‖H‖ ^ 2) := by
  have he : τ ^ 2 * (Real.sqrt τ)⁻¹ ^ 2 = τ := by
    rw [inv_pow, Real.sq_sqrt ht.le]
    field_simp
  rw [bias, he, sub_self, abs_zero, zero_mul, add_zero]

theorem limiting_size (H V : Operator D) (ω : ℝ) {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) :
    τ * size H V ω (Real.sqrt τ)⁻¹ ≤ Real.sqrt τ * size H V ω 1 := by
  have hp := Real.sqrt_pos.mpr ht
  have hq := Real.sqrt_le_one.mpr hs
  have hr : τ ≤ Real.sqrt τ := by nlinarith [Real.sq_sqrt ht.le]
  have he : τ * (Real.sqrt τ)⁻¹ = Real.sqrt τ := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  unfold size
  rw [abs_of_pos (inv_pos.mpr hp), abs_one]
  linarith [mul_le_mul_of_nonneg_right hr (norm_nonneg (free H ω)),
    congrArg (fun x : ℝ => 2 * x * ‖interaction V‖) he]

theorem limiting_tail (H V : Operator D) (ω : ℝ) {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) :
    tail H V ω (Real.sqrt τ)⁻¹ τ ≤ τ ^ 2 * tailRate H V ω := by
  have h := limiting_size H V ω ht hs
  have hp := mul_nonneg ht.le (size_nonneg H V ω (Real.sqrt τ)⁻¹)
  have he : Real.sqrt τ ^ 4 = τ ^ 2 := by rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt ht.le]
  refine (add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp h 4)
    (by norm_num : (0 : ℝ) ≤ 24)) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp h 2) (mul_nonneg ht.le (norm_nonneg (free H ω))))).trans ?_
  rw [mul_pow _ _ 4, mul_pow _ _ 2, he, Real.sq_sqrt ht.le, tailRate]
  exact le_of_eq (by ring)

theorem scale_pass (m : ℕ) {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : τ ≤ 1) :
    passCost m (τ*a) (τ ^ 2*b) ≤ τ ^ 2 * passCost m a b := by
  have hm : 0 ≤ (m : ℝ) * (m-1) := by
    cases m with
    | zero => simp
    | succ k => push_cast; nlinarith
  unfold passCost
  have h := mul_nonneg (mul_nonneg (sq_nonneg τ) hm)
    (mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hs))
  linarith

/-- Pass constant including contributions of all ordered pairs. -/
def coefficient (G : GKSL D) (m : ℕ) (A B : ℝ) :=
  lindbladOneNorm G ^ 2 / 2 + passCost m A B

theorem coefficient_nonneg (G : GKSL D) (m : ℕ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ coefficient G m A B :=
  add_nonneg (by positivity) (passCost_nonneg m ha hb)

theorem scale_coefficient (G : GKSL D) (m n : ℕ) (hn : 0 < n)
    {t A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : t / n ≤ 1) :
    n * ((t / n) ^ 2 * lindbladOneNorm G ^ 2 / 2 +
      passCost m (t / n * A) ((t / n) ^ 2 * B)) ≤
    t ^ 2 / n * coefficient G m A B := by
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (scale_pass m ha hb hs)) (Nat.cast_nonneg _)).trans ?_
  unfold coefficient
  exact le_of_eq (by field_simp)

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
