/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Modes

@[expose] public section

/-!
# Time-one response of a coherence against an inactive state
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinResponse

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler

variable {D m : ℕ} {S : Spec D m} {X Y P : Operator D} {a b r : ℝ}

theorem eigen (hj : ∀ i, S.jump i = 0) (hx : X*S.ham = 0) (a : ℂ)
    (ha : S.ham*X = a • X) :
    S.flow 1 zero_le_one X = Complex.exp (-Complex.I*a) • X := by
  have h : S.generator X = (-Complex.I*a) • X := by
    rw [Spec.generator_apply,Spec.drift_adjoint,Spec.drift,gain_apply]
    simp only [gram,hj,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,
      Finset.sum_const_zero,smul_zero,sub_zero,Matrix.smul_mul,Matrix.mul_smul,
      ha,hx,smul_smul,add_zero]
  have he := lindbladSemigroup_eigenmode _ _ _ h 1
  rw [Complex.ofReal_one,one_mul] at he
  exact he

/-- Two spin eigenoperators from a coherence annihilating the
Hamiltonian on its right, with a quadratic relation on its left. -/
theorem pair (hj : ∀ i, S.jump i = 0) (hx : X*S.ham = 0)
    (h : S.ham*(S.ham*X) = (r:ℂ)^2 • X) :
    let a := (r:ℂ) • X
    let z := S.ham*X
    let F := S.flow 1 zero_le_one
    F (a+z) = Complex.exp (-(r:ℂ)*Complex.I) • (a+z) ∧
      F (a-z) = Complex.exp ((r:ℂ)*Complex.I) • (a-z) := by
  intro a z F
  have ha : a*S.ham = 0 := by rw [show a = (r:ℂ) • X from rfl,Matrix.smul_mul,hx,smul_zero]
  have hz : z*S.ham = 0 := by rw [show z = S.ham*X from rfl,Matrix.mul_assoc,hx,Matrix.mul_zero]
  have h₀ : S.ham*a = (r:ℂ) • z := Matrix.mul_smul _ _ _
  have h₁ : S.ham*z = (r:ℂ)^2 • X := h
  constructor
  · rw [show -(r:ℂ)*Complex.I = -Complex.I*r by ring]
    refine eigen hj (by rw [Matrix.add_mul,ha,hz,add_zero]) _ ?_
    rw [Matrix.mul_add,h₀,h₁]
    unfold a
    module
  · rw [show (r:ℂ)*Complex.I = -Complex.I * -r by ring]
    refine eigen hj (by rw [Matrix.sub_mul,ha,hz,sub_zero]) _ ?_
    rw [Matrix.mul_sub,h₀,h₁]
    unfold a
    module

end Qatlib.Papers.LindbladSim16.MainResults.SpinResponse
