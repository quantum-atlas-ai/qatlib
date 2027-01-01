/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionPowers

@[expose] public section

/-!
# Taylor expansion of the actual reduced unitary

The cubic term is kept inside the partial trace. Taking its norm too early
would lose the parity cancellation in the weak-coupling limit.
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

variable {D E : ℕ}

/-- Anti-Hermitian exponent of one collision. -/
def exponent {ι : Type} (H : Matrix ι ι ℂ) (τ : ℝ) := (-(Complex.I * (τ : ℂ))) • H

theorem exponent_skew {ι : Type} {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (τ : ℝ) :
    (exponent H τ)ᴴ = -exponent H τ := by
  unfold exponent
  rw [Matrix.conjTranspose_smul, hH.eq]
  simp

theorem exponent_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖exponent H τ‖ = τ * ‖H‖ := by
  rw [exponent, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ]

theorem joint_exp {H : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ}
    (hH : H.IsHermitian) (B : Operator E) (τ : ℝ) (X : Operator D) :
    riStepFromHamiltonian H B τ X =
      (pfConjExp (exponent H τ) (X ⊗ₖ B) 1).traceRight := by
  change (NormedSpace.exp (exponent H τ) * (X ⊗ₖ B) *
    (NormedSpace.exp (exponent H τ))ᴴ).traceRight = _
  rw [← Matrix.exp_conjTranspose, exponent_skew hH, pfConjExp, one_smul,
    neg_one_smul]

private theorem fourth {ι : Type} [Fintype ι] [DecidableEq ι] (A X : Matrix ι ι ℂ) :
    pfTaylorBefore (pfConjExp A X) 4 1 =
    X + pfAdPower A X 1 + (1 / 2 : ℂ) • pfAdPower A X 2 +
      (1 / 6 : ℂ) • pfAdPower A X 3 := by
  have hs (a : ℝ) (M : Matrix ι ι ℂ) : a • M = (a : ℂ) • M :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) a M
  rw [pfConjExp_taylor_ad_sum, Fin.sum_univ_four]
  norm_num [Nat.factorial, hs]

theorem reduced_fourth (H : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    {B : Operator E} (hb : B.trace = 1) (τ : ℝ) (X : Operator D) :
    (pfTaylorBefore (pfConjExp (exponent H τ) (X ⊗ₖ B)) 4 1).traceRight =
    secondStep H B τ X +
      (1 / 6 : ℂ) • (pfAdPower (exponent H τ) (X ⊗ₖ B) 3).traceRight := by
  have hd : (X ⊗ₖ B).traceRight = X := by
    ext i j
    change (∑ a, X i j * B a a) = X i j
    rw [← Finset.mul_sum]
    exact congrArg (X i j * ·) hb |>.trans (mul_one _)
  have hs : (-(Complex.I * (τ : ℂ))) ^ 2 = -((τ : ℂ) ^ 2) := by
    rw [neg_sq, mul_pow, Complex.I_sq, neg_one_mul]
  rw [fourth, Matrix.traceRight_add, Matrix.traceRight_smul]
  congr 1
  rw [exponent, power_scale _ _ _ 1, power_scale _ _ _ 2, hs, pow_one]
  simp only [Matrix.traceRight_add, Matrix.traceRight_smul, hd, pfAdPower_succ,
    pfAdPower_zero, pfComm, secondStep, RIBudgets.commutator]
  module

theorem cubic_remainder {H : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ}
    (hH : H.IsHermitian) {B : Operator E} (hB : IsDensityOperator B) (τ : ℝ)
    (X : Operator D) :
    (riStepFromHamiltonian H B τ X - secondStep H B τ X).traceNorm ≤
      (2 * ‖exponent H τ‖) ^ 4 / 24 * X.traceNorm +
      (1 / 6) * (pfAdPower (exponent H τ) (X ⊗ₖ B) 3).traceRight.traceNorm := by
  let A := exponent H τ
  let Y := X ⊗ₖ B
  have h := taylor_le A Y (exponent_skew hH τ) 3
  have he := (discard_le _).trans h
  rw [Matrix.traceRight_sub, ← joint_exp hH, reduced_fourth H hB.2] at he
  change _ ≤ (2 * ‖A‖) ^ 4 / ((4 : ℕ).factorial : ℝ) * Y.traceNorm at he
  norm_num [Nat.factorial] at he
  let Z := (1 / 6 : ℂ) • (pfAdPower A Y 3).traceRight
  have ht (U V : Operator D) : U - V = U - (V + Z) + Z := by abel
  rw [ht]
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add
    (he.trans (mul_le_mul_of_nonneg_left (append_le hB X) (by positivity))) ?_)
  unfold Z
  rw [Matrix.traceNorm_smul]
  norm_num [A,Y]

end Qatlib.Papers.RepeatedLind23.MainResults.Collision
