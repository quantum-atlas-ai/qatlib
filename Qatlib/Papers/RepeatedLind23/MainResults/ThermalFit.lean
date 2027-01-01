/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalBounds
public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionPass

@[expose] public section

/-!
# One-step estimates for the actual and the truncated evolution

The channel contracts the trace norm. For the truncation we derive a
growth factor from its distance to the channel.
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

/-- A dimension-free estimate of the one-interaction generator norm. -/
def rate (H V : Operator D) : ℝ := 2 * ‖H‖ + 2 * ‖interaction V‖ ^ 2

/-- The second-order residual including a possible mismatch of coupling. -/
def bias (H V : Operator D) (g τ : ℝ) : ℝ :=
  τ ^ 2 * (2 * ‖H‖ ^ 2) + |τ ^ 2 * g ^ 2 - τ| * (2 * ‖interaction V‖ ^ 2)

theorem bias_nonneg (H V : Operator D) (g τ : ℝ) : 0 ≤ bias H V g τ := by
  unfold bias
  positivity

theorem tail_nonneg (H V : Operator D) (ω g : ℝ) {τ : ℝ} (ht : 0 ≤ τ) :
    0 ≤ tail H V ω g τ := by
  unfold tail
  positivity

theorem fit_both {H : Operator D} (hH : H.IsHermitian) (V : Operator D) (ω p g : ℝ)
    (hb : IsDensityOperator (state p)) {τ : ℝ} (ht : 0 ≤ τ)
    {A B R : ℝ} (ha : rate H V ≤ A) (hc : bias H V g τ ≤ B) (hr : tail H V ω g τ ≤ R) :
    Fits (riStepFromHamiltonian (joint H V ω g) (state p) τ)
      (fun X => (τ : ℂ) • generator H V p X) (τ*A) (B+R) 0 ∧
    Fits (secondStep (joint H V ω g) (state p) τ)
      (fun X => (τ : ℂ) • generator H V p X) (τ*A) B R := by
  let F := riStepFromHamiltonian (joint H V ω g) (state p) τ
  let T := secondStep (joint H V ω g) (state p) τ
  let L := fun X => (τ : ℂ) • generator H V p X
  have ha0 : 0 ≤ A := le_trans (by unfold rate; positivity) ha
  have hb0 := (bias_nonneg _ _ _ _).trans hc
  have hr0 := (tail_nonneg H V ω g ht).trans hr
  have hL (X Y : Operator D) : L (X - Y) = L X - L Y := by
    unfold L
    rw [generator_sub, smul_sub]
  have hA (X : Operator D) : (L X).traceNorm ≤ τ*A * X.traceNorm := by
    unfold L
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Thermal.generator_le H V X hb).trans
      (mul_le_mul_of_nonneg_right ha (Matrix.traceNorm_nonneg _))) ht
  have hF (X : Operator D) : (F X).traceNorm ≤ X.traceNorm :=
    step_le (joint_hermitian hH V ω g) hb τ X
  have hR (X : Operator D) : (F X - T X).traceNorm ≤ R * X.traceNorm :=
    (truncation hH V X ω p g hb ht).trans (mul_le_mul_of_nonneg_right hr (Matrix.traceNorm_nonneg _))
  have hT (X : Operator D) : (T X - (X + L X)).traceNorm ≤ B * X.traceNorm :=
    (mismatch H V X ω g τ hb).trans (mul_le_mul_of_nonneg_right hc (Matrix.traceNorm_nonneg _))
  constructor
  · refine ⟨by positivity,by positivity,le_rfl,hL,hA,?_,?_⟩
    · simpa only [Real.exp_zero, one_mul] using hF
    · intro X
      change (F X - (X + L X)).traceNorm ≤ _
      rw [show F X - (X + L X) = (F X - T X) + (T X - (X + L X)) by abel,
        Real.exp_zero, one_mul, add_comm B R, add_mul]
      exact (Matrix.traceNorm_add_le _ _).trans (add_le_add (hR X) (hT X))
  · refine ⟨by positivity,hb0,hr0,hL,hA,?_,?_⟩
    · intro X
      change (T X).traceNorm ≤ _
      rw [show T X = F X - (F X - T X) by abel]
      refine (triangle _ _).trans ((add_le_add (hF X) (hR X)).trans ?_)
      linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp R) (Matrix.traceNorm_nonneg X)]
    · intro X
      refine (hT X).trans (mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg X))
      exact le_mul_of_one_le_left hb0 (Real.one_le_exp hr0)

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
