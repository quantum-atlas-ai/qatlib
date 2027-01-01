/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.AppendixChecks
public import Qatlib.Papers.RepeatedLind23.MainResults.AppendixSplit
public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalGenerator

@[expose] public section

/-!
# An exactly solvable thermal interaction

With both free Hamiltonians zero, a maximally mixed bath and interaction
`Z ⊗ X`, the coherence contracts by a real cosine. This isolates the
contributions missed by Eq. (A8) and the mismatch in Eq. (A19).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.MatrixAlgebra.CliffordWalk

theorem spin_generator :
    Thermal.Matches CoherentBath.generator (fun _ : Fin 1 => pauliZ) (fun _ => 1 / 2) := by
  intro X
  rw [CoherentBath.dephase, Thermal.drift, CoherentBath.generator]
  simp only [RIBudgets.commutator, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero,
    zero_add, Fin.sum_univ_one]
  rw [Thermal.noise_formula, QubitPauli.pauliZ_conjTranspose]
  simp only [Qatlib.Papers.Dissipative15.Truncation.lindbladTerm,
    QubitPauli.pauliZ_conjTranspose, pauliZ_sq, Matrix.one_mul, Matrix.mul_one]
  module

theorem zero_free : Thermal.free (0 : Operator 2) 0 = 0 := by
  ext i j
  simp [Thermal.free, Thermal.energy]

theorem pulse_hamiltonian (g : ℝ) :
    Thermal.joint 0 pauliZ 0 g = (g : ℂ) • CoherentBath.coupling := by
  rw [Thermal.joint, zero_free, zero_add, spin_form QubitPauli.pauliZ_conjTranspose]
  rfl

private theorem spin_exp (τ g : ℝ) :
    NormedSpace.exp (Collision.exponent (Thermal.joint 0 pauliZ 0 g) τ) =
      (Real.cos (τ*g) : ℂ) • 1 -
      ((Real.sin (τ*g) : ℂ) * Complex.I) • CoherentBath.coupling := by
  have hs (a : ℝ) (Y : Thermal.Joint 2) : a • Y = (a : ℂ) • Y :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) a Y
  have he := exp_euler CoherentBath.coupling CoherentBath.coupling_sq (-(τ*g))
  rw [Real.cos_neg, Real.sin_neg, hs, hs, hs] at he
  rw [Collision.exponent, pulse_hamiltonian, smul_smul]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, smul_smul] at he
  rw [show -(Complex.I * (τ : ℂ)) * (g : ℂ) = -((τ : ℂ) * (g : ℂ)) * Complex.I
    by ring, he]
  module

private theorem spin_odd (X : Operator 2) :
    (CoherentBath.coupling * (X ⊗ₖ hot)).traceRight =
    ((X ⊗ₖ hot) * CoherentBath.coupling).traceRight := by
  have h := Thermal.centred pauliZ X (1 / 2)
  rw [spin_form QubitPauli.pauliZ_conjTranspose, RIBudgets.commutator, Matrix.traceRight_sub,
    sub_eq_zero] at h
  exact h

private theorem spin_even (X : Operator 2) :
    (CoherentBath.coupling * (X ⊗ₖ hot) * CoherentBath.coupling).traceRight =
    pauliZ * X * pauliZ := by
  rw [CoherentBath.coupling, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Thermal.discard, Matrix.trace_mul_cycle, pauliX_sq, Matrix.one_mul, hot_density.2, one_smul]

theorem pulse_action (τ g : ℝ) (X : Operator 2) :
    riStepFromHamiltonian (Thermal.joint 0 pauliZ 0 g) hot τ X =
      (Real.cos (τ*g) : ℂ) ^ 2 • X +
      (Real.sin (τ*g) : ℂ) ^ 2 • (pauliZ * X * pauliZ) := by
  have hs : star ((Real.sin (τ*g) : ℂ) * Complex.I) =
      -((Real.sin (τ*g) : ℂ) * Complex.I) := by simp [-Complex.ofReal_sin]
  have hc : star (Real.cos (τ*g) : ℂ) = (Real.cos (τ*g) : ℂ) := by
    simp [-Complex.ofReal_cos]
  change riStepMap (NormedSpace.exp (Collision.exponent (Thermal.joint 0 pauliZ 0 g) τ))
    hot X = _
  rw [spin_exp, riStepMap, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, CoherentBath.coupling_hermitian.eq, hs, hc]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.traceRight_sub, Matrix.traceRight_smul, Thermal.discard, hot_density.2,
    one_smul, spin_even, spin_odd]
  have hi : (Complex.I ^ 2 + 1) •
      ((Real.sin (τ*g) : ℂ) ^ 2 • (pauliZ * X * pauliZ)) = 0 := by simp [Complex.I_sq]
  conv_rhs => rw [← sub_zero (_ + _), ← hi]
  module

theorem pulse_lowering (τ g : ℝ) :
    riStepFromHamiltonian (Thermal.joint 0 pauliZ 0 g) hot τ CoherentBath.lowering =
      ((1 - 2 * Real.sin (τ*g) ^ 2 : ℝ) : ℂ) • CoherentBath.lowering := by
  have hc : Real.cos (τ*g) ^ 2 = 1 - Real.sin (τ*g) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (τ*g)]
  rw [pulse_action, CoherentBath.lowering_left, CoherentBath.lowering_right,
    ← Complex.ofReal_pow, hc]
  push_cast
  module

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
