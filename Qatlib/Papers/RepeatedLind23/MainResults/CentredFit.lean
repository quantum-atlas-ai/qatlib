/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CentredStep

@[expose] public section

/-!
# One estimate for full and second-order centred collisions

Use the same error allowance for both evolutions. It bounds the norm
growth of the truncated step as well.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Centred

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Thermal (Joint)

variable {D : ℕ}

/-- A common step-independent allowance for both maps. -/
def allowance (H : Operator D) (E : Operator 2) (J : Joint D) :=
  bias H E J + tail H E J

theorem allowance_nonneg (H : Operator D) (E : Operator 2) (J : Joint D) :
    0 ≤ allowance H E J := by
  have h := size_nonneg H E J 1
  unfold allowance bias tail
  positivity

theorem fits {H : Operator D} {E B : Operator 2} {J : Joint D}
    (hh : H.IsHermitian) (he : E.IsHermitian) (hj : J.IsHermitian)
    (hb : IsDensityOperator B) (hc : CentredAt J B)
    {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) {a b : ℝ}
    (ha : 2 * ‖H‖ + 2 * ‖J‖ ^ 2 ≤ a) (hd : allowance H E J ≤ b)
    (f : Operator D → Operator D)
    (hf : f = riStepFromHamiltonian (limiting H E J τ) B τ ∨
          f = secondStep (limiting H E J τ) B τ) :
    Fits f (fun X => (τ : ℂ) • generator H J B X)
      (τ*a) (τ*Real.sqrt τ*b) (τ*Real.sqrt τ*b) := by
  let M := limiting H E J τ
  let F := riStepFromHamiltonian M B τ
  let T := secondStep M B τ
  let L (X : Operator D) := (τ : ℂ) • generator H J B X
  let r := τ * Real.sqrt τ * b
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  have hb' := (allowance_nonneg _ _ _).trans hd
  have hr : 0 ≤ r := by unfold r; positivity
  have hT (X : Operator D) : (T X - (X + L X)).traceNorm ≤
      τ * Real.sqrt τ * bias H E J * X.traceNorm := limiting_bias H X E hc hb ht hs
  have hF (X : Operator D) : (F X).traceNorm ≤ X.traceNorm :=
    step_le (hermitian hh he hj _) hb τ X
  have h₁ (X : Operator D) : (F X - f X).traceNorm ≤
      τ * Real.sqrt τ * tail H E J * X.traceNorm := by
    rcases hf with rfl | rfl
    · change (F X - F X).traceNorm ≤ _
      rw [sub_self, Matrix.traceNorm_zero]
      have hx := Matrix.traceNorm_nonneg X
      have hk := size_nonneg H E J 1
      unfold tail
      positivity
    · exact limiting_tail hh he hj hb ht hs
  have h₂ (X : Operator D) : (f X - T X).traceNorm ≤
      τ * Real.sqrt τ * tail H E J * X.traceNorm := by
    rcases hf with rfl | rfl
    · exact limiting_tail hh he hj hb ht hs
    · change (T X - T X).traceNorm ≤ _
      rw [sub_self, Matrix.traceNorm_zero]
      have hx := Matrix.traceNorm_nonneg X
      have hk := size_nonneg H E J 1
      unfold tail
      positivity
  refine ⟨by positivity,hr,hr,?_,?_,?_,?_⟩
  · intro X Y
    dsimp only
    rw [generator_sub, smul_sub]
  · intro X
    change ((τ : ℂ) • generator H J B X).traceNorm ≤ _
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((generator_le H X J hb).trans
      (mul_le_mul_of_nonneg_right ha (Matrix.traceNorm_nonneg _))) ht.le
  · intro X
    rw [show f X = F X - (F X - f X) by abel]
    refine (triangle _ _).trans ((add_le_add (hF X) (h₁ X)).trans ?_)
    have hx := Matrix.traceNorm_nonneg X
    have hq : tail H E J ≤ b := le_trans (le_add_of_nonneg_left
      (by unfold bias; exact mul_nonneg (by positivity) (size_nonneg _ _ _ _))) hd
    have hz : τ * Real.sqrt τ * tail H E J + 1 ≤ Real.exp r :=
      (add_le_add_left (mul_le_mul_of_nonneg_left hq (by positivity)) 1).trans
        (Real.add_one_le_exp r)
    linarith [mul_le_mul_of_nonneg_right hz hx]
  · intro X
    change (f X - (X + L X)).traceNorm ≤ Real.exp r * r * X.traceNorm
    rw [show f X - (X + L X) = (f X - T X) + (T X - (X + L X)) by abel]
    refine (Matrix.traceNorm_add_le _ _).trans ((add_le_add (h₂ X) (hT X)).trans ?_)
    rw [← add_mul, ← mul_add, add_comm (tail _ _ _) _]
    refine mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans
      (le_mul_of_one_le_left hr (Real.one_le_exp hr))

end Qatlib.Papers.RepeatedLind23.MainResults.Centred
