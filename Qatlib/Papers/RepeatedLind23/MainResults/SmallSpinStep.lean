/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SmallSpinCubic
public import Qatlib.Papers.RepeatedLind23.MainResults.SmallSpinPower

@[expose] public section

/-!
# Approximation by the actual cubic step

The linear and quadratic truncation fixes the real decrement. The cubic
commutator adds a coherent phase. A trace bound on the fourth-order
remainder controls the full reduced channel on the chosen input.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Appendix
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath (lowering lowering_norm)
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.LieStrang

theorem second (g : ℝ) {τ : ℝ} (ht : 0 < τ) :
    secondStep (pulse g τ) bath τ lowering =
      ((1 - τ * g^2 / 2 : ℝ) : ℂ) • lowering := by
  have h := matched g lowering
  rw [eigen,Fin.sum_univ_one,show (model g).ham = 0 by rfl] at h
  rw [pulse,bath,Thermal.second_limiting _ _ _ _ _ ht,Thermal.generator,← h]
  simp only [Thermal.curvature,RIBudgets.commutator,Matrix.zero_mul,Matrix.mul_zero,
    sub_zero,smul_zero,add_zero]
  push_cast
  module

theorem exponent_size {g τ : ℝ} (hg : 0 < g) (ht : 0 < τ) (hs : τ ≤ 1) :
    2 * ‖exponent (pulse g τ) τ‖ ≤ 4 * g * Real.sqrt τ := by
  have hm : ‖Thermal.interaction (jump g)‖ ≤ g := by
    have h := strength g
    rw [abs_of_pos hg] at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h.le
  have hu := (hamiltonian_bound 0 (jump g) (-g) (Real.sqrt τ)⁻¹ 0).2
  rw [norm_zero,zero_add,Thermal.energy,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_neg,abs_of_pos hg,z_norm,mul_one,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht))] at hu
  have hτ : τ ≤ Real.sqrt τ := by
    nlinarith [Real.sq_sqrt ht.le,Real.sqrt_nonneg τ,Real.sqrt_le_one.mpr hs]
  have hid : τ * (Real.sqrt τ)⁻¹ = Real.sqrt τ := by rw [← div_eq_mul_inv,Real.div_sqrt]
  rw [exponent_norm _ ht.le,pulse,Thermal.limiting,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hu ht.le).trans ?_
  rw [mul_left_comm τ, mul_add, ← mul_assoc τ (Real.sqrt τ)⁻¹,hid]
  linarith only [mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg τ),
    mul_le_mul_of_nonneg_right hτ hg.le]

/-- A dimension-independent bound on the error of the cubic surrogate. -/
theorem local_error {g τ : ℝ} (hg : 0 < g) (ht : 0 < τ) (hs : τ ≤ 1) :
    (riStepFromHamiltonian (pulse g τ) bath τ lowering -
      scalar g τ • lowering).traceNorm ≤ 11 * g^4 * τ^2 := by
  let A := exponent (pulse g τ) τ
  let Y := lowering ⊗ₖ bath
  have h := taylor_le A Y (exponent_skew (pulse_hermitian g τ) τ) 3
  have he := (discard_le _).trans h
  rw [Matrix.traceRight_sub, ← joint_exp (pulse_hermitian g τ),
    reduced_fourth _ density.2, second g ht, reduced_cubic g ht] at he
  change _ ≤ (2 * ‖A‖) ^ 4 / ((4 : ℕ).factorial : ℝ) * Y.traceNorm at he
  have hq : ((1 - τ * g^2 / 2 : ℝ) : ℂ) • lowering +
      (1/6 : ℂ) • ((((g^3*τ^2 : ℝ) : ℂ) * Complex.I) • lowering) =
      scalar g τ • lowering := by
    unfold scalar
    push_cast
    module
  rw [hq] at he
  have hy : Y.traceNorm ≤ 1 := (append_le density lowering).trans lowering_norm.le
  refine he.trans ((mul_le_of_le_one_right (by positivity) hy).trans ?_)
  norm_num [Nat.factorial]
  have hk := pow_le_pow_left₀ (by positivity) (exponent_size hg ht hs) 4
  rw [mul_pow (4*g), show Real.sqrt τ ^ 4 = τ ^ 2 by
    rw [show Real.sqrt τ ^ 4 = (Real.sqrt τ ^ 2)^2 by ring,Real.sq_sqrt ht.le]] at hk
  unfold A
  linarith only [hk,mul_nonneg (pow_nonneg hg.le 4) (sq_nonneg τ)]

end Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin
