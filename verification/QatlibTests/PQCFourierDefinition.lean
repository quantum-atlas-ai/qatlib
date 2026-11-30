/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic.Transform
public import Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic.State

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.PQCFourierDefinition
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic
open scoped ComplexConjugate

/-- The canonical normalizer retains the original inverse-square-root formula. -/
theorem scale_defeq (G : Type*) [Fintype G] :
    fourierScale G = ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ := rfl

/-- The complete transform matrix is unchanged at every input/output basis. -/
theorem matrix_defeq (G : Type*) [AddCommGroup G] [Fintype G] :
    fourierMatrix G = fun χ x => fourierScale G * conj (χ x) := rfl

/-- The complete transform, including its conjugation convention, is unchanged. -/
theorem transform_defeq (G : Type*) [AddCommGroup G] [Fintype G] (v : G → ℂ) :
    fourier v = Matrix.mulVec (fourierMatrix G) v := rfl

/-- The adjoint inverse is unchanged on every dual input. -/
theorem inverse_defeq (G : Type*) [AddCommGroup G] [Fintype G] (v : AddChar G ℂ → ℂ) :
    fourierInv v = Matrix.mulVec (fourierMatrix G).conjTranspose v := rfl

/-- The original character state is reused without changing its amplitudes. -/
theorem character_defeq (G : Type*) [AddCommGroup G] [Fintype G] (c : AddChar G ℂ) :
    characterState c = fun x => fourierScale G * c x := rfl

/-- The left event is the same actual joint Born event. -/
theorem left_marginal_defeq (I J : Type*) [Fintype J] (v : QState (I × J)) (s : Finset I) :
    MarginalProbLeft v s = MeasureProb v (s ×ˢ Finset.univ) := rfl

/-- The right event is the same actual joint Born event. -/
theorem right_marginal_defeq (I J : Type*) [Fintype I] (v : QState (I × J)) (s : Finset J) :
    MarginalProbRight v s = MeasureProb v (Finset.univ ×ˢ s) := rfl
end QatlibTests.PQCFourierDefinition
