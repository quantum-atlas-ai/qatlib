/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalSecond
public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionExpansion

@[expose] public section

/-!
# One-step trace error for thermal qubits

The odd pure interaction cube vanishes before taking norms. Every other
cubic term retains a free factor. This accounts for the cubic coupling
scale separately from the quartic exponential remainder.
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
open Qatlib.Concepts.TrotterFormula.GeneralOrder

variable {D : ℕ}

/-- The commutator scale at general coupling in Appendix A. -/
def size (H V : Operator D) (ω g : ℝ) : ℝ :=
  2 * ‖free H ω‖ + 2 * |g| * ‖interaction V‖

theorem size_nonneg (H V : Operator D) (ω g : ℝ) : 0 ≤ size H V ω g := by
  unfold size
  positivity

/-- The third- and fourth-order terms beyond the truncated channel. -/
def tail (H V : Operator D) (ω g τ : ℝ) : ℝ :=
  (τ * size H V ω g) ^ 4 / 24 + τ * ‖free H ω‖ * (τ * size H V ω g) ^ 2

theorem split_exponent (H V : Operator D) (ω g τ : ℝ) :
    exponent (joint H V ω g) τ =
      exponent (free H ω) τ + (g : ℂ) • exponent (interaction V) τ := by
  simp only [exponent, joint, smul_add, smul_smul, mul_comm]

theorem exponent_bound (H V : Operator D) (ω g : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    2 * ‖exponent (joint H V ω g) τ‖ ≤ τ * size H V ω g := by
  rw [split_exponent]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, exponent_norm _ hτ,
    exponent_norm _ hτ, size]
  exact le_of_eq (by ring)

theorem cubic_bound (H V X : Operator D) (ω p g : ℝ) (hb : IsDensityOperator (state p))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (pfAdPower (exponent (joint H V ω g) τ) (X ⊗ₖ state p) 3).traceRight.traceNorm ≤
      6 * τ * ‖free H ω‖ * (τ * size H V ω g) ^ 2 * X.traceNorm := by
  let A := exponent (free H ω) τ
  let B := (g : ℂ) • exponent (interaction V) τ
  let Y := X ⊗ₖ state p
  have h0 : (pfAdPower B Y 3).traceRight = 0 := by
    unfold B exponent
    rw [smul_smul, power_scale, Matrix.traceRight_smul]
    change _ • ((RIBudgets.commutator (interaction V))^[3] (X ⊗ₖ state p)).traceRight = 0
    rw [odd_power V X p 3 (by decide), smul_zero]
  have ha : 2 * ‖A‖ ≤ 2 * (τ * ‖free H ω‖) := by rw [exponent_norm _ hτ]
  have hb' : 2 * ‖B‖ ≤ 2 * (|g| * (τ * ‖interaction V‖)) := by
    unfold B
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, exponent_norm _ hτ]
  have hc := (discard_le _).trans (mixed_power_le A B Y 2 ha hb')
  rw [Matrix.traceRight_sub, h0, sub_zero] at hc
  rw [split_exponent]
  refine hc.trans ?_
  have he : (↑(2 : ℕ) + 1 : ℝ) * (2 * (τ * ‖free H ω‖)) *
      (2 * (τ * ‖free H ω‖) + 2 * (|g| * (τ * ‖interaction V‖))) ^ 2 =
      6 * τ * ‖free H ω‖ * (τ * size H V ω g) ^ 2 := by
    unfold size
    push_cast
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (append_le hb X) (by positivity)

/-- General coupling estimate with no large- or small-time hypothesis beyond `τ ≥ 0`. -/
theorem truncation {H : Operator D} (hH : H.IsHermitian) (V X : Operator D) (ω p g : ℝ)
    (hb : IsDensityOperator (state p)) {τ : ℝ} (hτ : 0 ≤ τ) :
    (riStepFromHamiltonian (joint H V ω g) (state p) τ X -
      secondStep (joint H V ω g) (state p) τ X).traceNorm ≤ tail H V ω g τ * X.traceNorm := by
  refine (cubic_remainder (joint_hermitian hH V ω g) hb τ X).trans ?_
  rw [tail, add_mul]
  apply add_le_add
  · have hx := Matrix.traceNorm_nonneg X
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (exponent_bound H V ω g hτ) _) (by norm_num)) hx
  · refine (mul_le_mul_of_nonneg_left (cubic_bound H V X ω p g hb hτ)
        (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans ?_
    exact le_of_eq (by ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
