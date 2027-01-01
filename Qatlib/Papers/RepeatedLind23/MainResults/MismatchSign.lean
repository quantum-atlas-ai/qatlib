/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.MismatchIdentity
public import Qatlib.Papers.RepeatedLind23.MainResults.SpinObstruction

@[expose] public section

/-!
# A sign check on the tails in Eq. (A10)

The unscaled coupling is zero. Both free Hamiltonians vanish. For every
small positive duration, reversing only the tails gives a value larger
than the entire induced norm in Eq. (A9).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Foundations.PureStateMath.QubitPauli

private theorem spin_difference (X : Operator 2) (τ : ℝ) :
    riStepFromHamiltonian (Thermal.limiting 0 pauliZ 0 τ) hot τ X -
    riStepFromHamiltonian (Thermal.joint 0 pauliZ 0 0) hot τ X =
    ((Real.sin (Real.sqrt τ) ^ 2 : ℝ) : ℂ) • (pauliZ * X * pauliZ - X) := by
  have h : τ * (Real.sqrt τ)⁻¹ = Real.sqrt τ := by rw [← div_eq_mul_inv,Real.div_sqrt]
  rw [Thermal.limiting, pulse_action, pulse_action, h, mul_zero,
    Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one,
    ← Complex.ofReal_pow, show Real.cos (Real.sqrt τ) ^ 2 =
      1 - Real.sin (Real.sqrt τ) ^ 2 by linarith [Real.sin_sq_add_cos_sq (Real.sqrt τ)]]
  push_cast
  module

theorem spin_distance (τ : ℝ) :
    distance hot τ (Thermal.limiting 0 pauliZ 0 τ) (Thermal.joint 0 pauliZ 0 0) =
      2 * Real.sin (Real.sqrt τ) ^ 2 := by
  apply le_antisymm
  · refine induced_le ?_
    intro X hx
    rw [spin_difference, Matrix.traceNorm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm 2]
    refine mul_le_mul_of_nonneg_left ((triangle _ _).trans ?_) (sq_nonneg _)
    have h := Matrix.traceNorm_mul_le_opNorm_traceNorm pauliZ X
    have h' := Matrix.traceNorm_mul_le_traceNorm_opNorm (pauliZ * X) pauliZ
    rw [z_norm] at h h'
    linarith only [h,h',hx]
  · have h₁ : (Thermal.limiting 0 pauliZ 0 τ).IsHermitian :=
      Thermal.joint_hermitian Matrix.isHermitian_zero pauliZ 0 _
    refine le_trans ?_ (test_distance hot_density τ
      h₁
      (Thermal.joint_hermitian Matrix.isHermitian_zero pauliZ 0 0) lowering_norm.le)
    rw [spin_difference, lowering_left, lowering_right,
      show -lowering - lowering = (-2 : ℂ) • lowering by module,
      Matrix.traceNorm_smul, Matrix.traceNorm_smul, norm_neg, Complex.norm_ofNat, lowering_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_of_eq (by ring)

private theorem spin_second {τ : ℝ} (ht : 0 < τ) :
    secondStep (Thermal.limiting 0 pauliZ 0 τ) hot τ lowering -
    secondStep (Thermal.joint 0 pauliZ 0 0) hot τ lowering =
    ((-2 * τ : ℝ) : ℂ) • lowering := by
  have h := spin_generator lowering
  rw [dephase, lowering_left, lowering_right, Thermal.drift, generator] at h
  simp only [RIBudgets.commutator, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero,
    zero_add, Fin.sum_univ_one] at h
  rw [hot, truncated_difference _ _ _ _ _ _ ht, ← h]
  push_cast
  module

/-- The order of the two tails cannot be reversed independently of the
second-order terms, even inside the final trace norm. -/
theorem wrong_tail_order {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) :
    let A := Thermal.limiting 0 pauliZ 0 τ
    let C := Thermal.joint 0 pauliZ 0 0
    distance hot τ A C <
      (higher C hot τ lowering - higher A hot τ lowering +
        (secondStep A hot τ lowering - secondStep C hot τ lowering)).traceNorm := by
  intro A C
  have h : Real.sin (Real.sqrt τ) ^ 2 < τ := by
    have h₁ := Real.sin_lt (Real.sqrt_pos.mpr ht)
    have h₂ := Real.sin_nonneg_of_nonneg_of_le_pi (Real.sqrt_nonneg τ)
      ((Real.sqrt_le_one.mpr hs).trans (by linarith [Real.pi_gt_three]))
    nlinarith [Real.sq_sqrt ht.le]
  have hw : higher C hot τ lowering - higher A hot τ lowering +
      (secondStep A hot τ lowering - secondStep C hot τ lowering) =
      ((2 * Real.sin (Real.sqrt τ) ^ 2 - 4 * τ : ℝ) : ℂ) • lowering := by
    rw [higher,higher,show riStepFromHamiltonian C hot τ lowering -
        secondStep C hot τ lowering - (riStepFromHamiltonian A hot τ lowering -
        secondStep A hot τ lowering) =
      (secondStep A hot τ lowering - secondStep C hot τ lowering) -
        (riStepFromHamiltonian A hot τ lowering - riStepFromHamiltonian C hot τ lowering) by abel]
    unfold A C
    rw [spin_second ht, spin_difference, lowering_left, lowering_right]
    push_cast
    module
  rw [hw,Matrix.traceNorm_smul,lowering_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  unfold A C
  rw [spin_distance, abs_of_neg (by linarith)]
  linarith

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
