/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws

/-!
# Sampling, coherent preparation, and reflection access

[GilyenLi2019DistribTesting], Definitions 1–2. Classical samples reveal
outcomes, quantum samples provide copies, and coherent preparation supplies
a unitary with a specified purified output. Reflection about that output is
represented by its rank-one projector.
-/

@[expose] public section

namespace Qatlib.Concepts.DistribAccess.Access

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open scoped BigOperators

/-- A real probability mass function on a finite index type. -/
@[ext] structure Distribution (ι : Type) [Fintype ι] where
  weight : ι → ℝ
  nonnegative : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

/-- The outcome law of a requested classical sample. -/
structure ClassicalSample {ι : Type} [Fintype ι] (target : Distribution ι) where
  outcomeLaw : Distribution ι
  agrees : ∀ i, outcomeLaw.weight i = target.weight i

/-- An exact quantum sample is a delivered state certified to equal the target. -/
abbrev QuantumSample {n : Nat} (target : DensityOperator n) :=
  { delivered : DensityOperator n // delivered = target }

/-- Purified access supplies the full preparation unitary. The system
register comes first, so taking the right partial trace discards the
environment. Its inverse is the group inverse of the same unitary. -/
structure PurifiedAccess {n : Nat} (target : DensityOperator n) (environment : Nat) where
  zeroState : Fin n × Fin environment
  preparation : Matrix.unitaryGroup (Fin n × Fin environment) ℂ
  prepared : QState (Fin n × Fin environment)
  normalized : Normalized prepared
  prepares : ∀ i, (preparation : Matrix _ _ ℂ) i zeroState = prepared i
  reduces : PartialTrace (outerProduct prepared) = target.val

/-- An oracle about the prepared vector acts by its rank-one reflection. -/
structure ReflectionAccess {ι : Type} [Fintype ι] [DecidableEq ι] (state : QState ι) where
  operation : Matrix.unitaryGroup ι ℂ
  agrees : (operation : Matrix ι ι ℂ) = ReflectionAbout (outerProduct state)

/-- A normalized purification determines a unitary reflection oracle. -/
noncomputable def PurifiedAccess.reflection {n environment : Nat} {target : DensityOperator n}
    (access : PurifiedAccess target environment) : ReflectionAccess access.prepared :=
  ⟨⟨_, outerProduct_reflection_unitary access.normalized⟩, rfl⟩

/-- Applying the specified reflection twice acts as the identity. -/
theorem reflection_mul_self {ι : Type} [Fintype ι] [DecidableEq ι] {state : QState ι}
    (access : ReflectionAccess state) (normalized : Normalized state) :
    (access.operation : Matrix ι ι ℂ) * access.operation = 1 := by
  rw [access.agrees]
  exact reflectionAbout_mul_self (isOrthogonalProjector_outerProduct normalized)

end Qatlib.Concepts.DistribAccess.Access
