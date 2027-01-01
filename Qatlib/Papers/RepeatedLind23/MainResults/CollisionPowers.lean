/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionIntegral

@[expose] public section

/-!
# Mixed terms in the third-order expansion

Remove the pure interaction power before estimating. The telescoping bound
charges one free factor in every remaining term.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Collision

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.LieStrang

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem power_scale (A X : Matrix ι ι ℂ) (z : ℂ) (k : ℕ) :
    pfAdPower (z • A) X k = z ^ k • pfAdPower A X k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pfAdPower_succ, ih, pfAdPower_succ, pow_succ']
    simp only [pfComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, mul_comm]

omit [DecidableEq ι] in
private theorem split_power (A B X : Matrix ι ι ℂ) (k : ℕ) :
    pfAdPower (A + B) X (k+1) - pfAdPower B X (k+1) =
    commutator A (pfAdPower (A + B) X k) +
      commutator B (pfAdPower (A + B) X k - pfAdPower B X k) := by
  rw [pfAdPower_succ, pfAdPower_succ]
  simp only [pfComm, RIBudgets.commutator, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.sub_mul]
  abel

theorem mixed_power_le (A B X : Matrix ι ι ℂ) (k : ℕ) {a b : ℝ}
    (ha : 2 * ‖A‖ ≤ a) (hb : 2 * ‖B‖ ≤ b) :
    (pfAdPower (A + B) X (k+1) - pfAdPower B X (k+1)).traceNorm ≤
      (k+1 : ℝ) * a * (a+b)^k * X.traceNorm := by
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  have hb' : 0 ≤ b := le_trans (by positivity) hb
  have hab : 2 * ‖A + B‖ ≤ a + b := by linarith [norm_add_le A B]
  have hx := Matrix.traceNorm_nonneg X
  induction k with
  | zero =>
    rw [split_power]
    simp only [pfAdPower_zero, sub_self, RIBudgets.commutator, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul]
    exact (bracket_le A X).trans (mul_le_mul_of_nonneg_right ha hx)
  | succ k ih =>
    rw [split_power]
    refine (Matrix.traceNorm_add_le _ _).trans ?_
    have h₁ : (commutator A (pfAdPower (A+B) X (k+1))).traceNorm ≤
        a * ((a+b)^(k+1) * X.traceNorm) := by
      refine (bracket_le _ _).trans (mul_le_mul ha
        ((power_le _ _ _).trans ?_) (Matrix.traceNorm_nonneg _) ha')
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hab _) hx
    have h₂ : (commutator B (pfAdPower (A+B) X (k+1) - pfAdPower B X (k+1))).traceNorm ≤
        (a+b) * ((k+1 : ℝ) * a * (a+b)^k * X.traceNorm) := by
      refine (bracket_le _ _).trans (mul_le_mul (hb.trans ?_) ih
        (Matrix.traceNorm_nonneg _) (by positivity))
      linarith
    refine (add_le_add h₁ h₂).trans ?_
    push_cast
    exact le_of_eq (by ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Collision
