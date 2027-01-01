/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin

@[expose] public section

/-!
# The cubic commutator left by a diagonal thermal bath

On the system coherence matrix unit, the two blocks of the Hamiltonian
act on the left and on the right by different bath matrices. This
reduces the calculation to three applications on a single qubit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Appendix
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath (lowering lowering_norm)
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.LieStrang

/-- The actual Hamiltonian of the single interaction. -/
def pulse (g τ : ℝ) := Thermal.limiting 0 (jump g) (-g) τ

theorem pulse_hermitian (g τ : ℝ) : (pulse g τ).IsHermitian :=
  Thermal.joint_hermitian Matrix.isHermitian_zero _ _ _

private def reduced (c : ℂ) (Y : Operator 2) :=
  (-1 : ℂ) • (pauliZ * Y) + c • (pauliX * Y) + Y * pauliZ

private theorem bracket (g τ : ℝ) (Y : Operator 2) :
    pfComm (pulse g τ) (lowering ⊗ₖ Y) =
      (g : ℂ) • (lowering ⊗ₖ reduced ((Real.sqrt τ)⁻¹ : ℝ) Y) := by
  rw [pfComm,pulse,Thermal.limiting,Thermal.joint,spin_form (hermitian g)]
  simp only [Thermal.free,jump,Thermal.energy,Matrix.zero_kronecker,zero_add,reduced,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    projector.2.1,projector.2.2,Matrix.kronecker_add,Matrix.kronecker_smul,Matrix.smul_kronecker,
    Complex.ofReal_neg]
  module

private theorem cube (c : ℂ) :
    (reduced c (reduced c (reduced c bath))).trace = c^2 := by
  have h (Y : Operator 2) :
      reduced c Y 0 0 = c * Y 1 0 ∧ reduced c Y 1 1 = c * Y 0 1 ∧
      reduced c Y 1 0 = c * Y 0 0 + 2 * Y 1 0 ∧
      reduced c Y 0 1 = c * Y 1 1 - 2 * Y 0 1 := by
    simp only [reduced, Matrix.add_apply, Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two]
    norm_num [pauliZ, pauliX]
    constructor <;> ring
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,(h _).1,
    (h _).2.1,(h _).2.2.1,(h _).2.2.2]
  norm_num [bath,Thermal.state]
  ring

theorem third (g τ : ℝ) :
    (pfAdPower (pulse g τ) (lowering ⊗ₖ bath) 3).traceRight =
      ((g : ℂ)^3 * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ)^2) • lowering := by
  have h (A Y : Joint 2) (z : ℂ) : pfComm A (z • Y) = z • pfComm A Y := by
    rw [pfComm,pfComm,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  rw [pfAdPower_succ,pfAdPower_succ,pfAdPower_succ,pfAdPower_zero,
    bracket,h,bracket,h,h,bracket,Matrix.traceRight_smul,Matrix.traceRight_smul,
    Matrix.traceRight_smul,Thermal.discard,cube]
  module

theorem reduced_cubic (g : ℝ) {τ : ℝ} (ht : 0 < τ) :
    (pfAdPower (exponent (pulse g τ) τ) (lowering ⊗ₖ bath) 3).traceRight =
    (((g^3 * τ^2 : ℝ) : ℂ) * Complex.I) • lowering := by
  rw [exponent,power_scale,Matrix.traceRight_smul,third,smul_smul]
  congr 1
  push_cast
  have h := Thermal.limiting_coefficient ht
  rw [Complex.ofReal_inv] at h
  rw [show (-(Complex.I * (τ : ℂ)))^3 = -(Complex.I * (τ : ℂ))^3 by ring,mul_pow,show Complex.I^3 = -Complex.I by
    rw [pow_succ,Complex.I_sq,neg_one_mul]]
  linear_combination (g : ℂ)^3 * Complex.I * τ * h

end Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin
