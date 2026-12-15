/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Reflection and flow certificates for switching networks

[JefferyPass2024MultiWalk], Definitions 2.1, 2.7 and 3.5 and Equation (4).
Two arbitrary-rank orthogonal projectors specify the reflection step.
The two oriented coordinates of a cropped flow witness carry the
reciprocal-square-root edge weighting from the paper.
-/

@[expose] public section

namespace Qatlib.Concepts.WalkWitness.Certificates

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open scoped BigOperators

/-- The orthogonal projectors onto the two walk subspaces. -/
structure WalkProjections (I : Type) [Fintype I] [DecidableEq I] where
  first : Matrix I I ℂ
  second : Matrix I I ℂ
  firstProjection : IsOrthogonalProjector first
  secondProjection : IsOrthogonalProjector second

/-- The product of the two reflections used for phase estimation. -/
noncomputable def WalkProjections.step {I : Type} [Fintype I] [DecidableEq I]
    (spaces : WalkProjections I) : Matrix.unitaryGroup I ℂ :=
  ⟨_, reflectionAbout_unitary spaces.firstProjection⟩ *
    ⟨_, reflectionAbout_unitary spaces.secondProjection⟩

/-- The linear part of a positive witness is orthogonal to both spaces. -/
def InCommonKernel {I : Type} [Fintype I] [DecidableEq I]
    (spaces : WalkProjections I) (state : QState I) : Prop :=
  ApplyGate spaces.first state = 0 ∧ ApplyGate spaces.second state = 0

/-- A positive witness lies in the common kernel and overlaps the start state. -/
def IsPositiveWitness {I : Type} [Fintype I] [DecidableEq I]
    (spaces : WalkProjections I) (start state : QState I) : Prop :=
  InCommonKernel spaces state ∧ Inner start state ≠ 0

/-- A negative witness decomposes the start state into parts in the two ranges. -/
def IsNegativeWitness {I : Type} [Fintype I] [DecidableEq I]
    (spaces : WalkProjections I) (start part : QState I) : Prop :=
  ApplyGate spaces.first part = part ∧ ApplyGate spaces.second (start - part) = start - part

/-- A positive-witness vector is a zero-phase state of the walk. -/
theorem walk_step_fixes_common_kernel {I : Type} [Fintype I] [DecidableEq I]
    (spaces : WalkProjections I) {state : QState I} (witness : InCommonKernel spaces state) :
    ApplyGate spaces.step.val state = state := by
  have second := applyGate_reflectionAbout_of_zero witness.2
  have first := applyGate_reflectionAbout_of_zero witness.1
  change (ReflectionAbout spaces.first * ReflectionAbout spaces.second) *ᵥ state = state
  rw [← Matrix.mulVec_mulVec]
  change ApplyGate (ReflectionAbout spaces.first)
    (ApplyGate (ReflectionAbout spaces.second) state) = state
  rw [second, show ApplyGate (ReflectionAbout spaces.first) (-state) =
    -ApplyGate (ReflectionAbout spaces.first) state from Matrix.mulVec_neg _ _, first, neg_neg]

/-- Net outward current in an orientation of an undirected graph. -/
noncomputable def divergence {E V : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (current : E → ℝ) (vertex : V) : ℝ :=
  (∑ e, if tail e = vertex then current e else 0) -
    (∑ e, if head e = vertex then current e else 0)

/-- The source and sink have net currents one and minus one. All other
vertices have zero net current, and closed switches carry no current. -/
def IsOpenUnitFlow {E V : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (active : E → Bool) (source sink : V) (current : E → ℝ) : Prop :=
  source ≠ sink ∧
    (∀ v, divergence tail head current v = if v = source then 1 else if v = sink then -1 else 0) ∧
    ∀ e, active e = false → current e = 0

/-- Equation (4) without the four boundary coordinates. The Boolean label
selects the orientation of the edge coordinate. -/
noncomputable def croppedCoefficient {E : Type} (weight current : E → ℝ)
    (edge : E) (forward : Bool) : ℝ :=
  if forward then current edge / Real.sqrt (weight edge)
  else -(current edge / Real.sqrt (weight edge))

/-- The real flow energy in Definition 2.1 for positive edge weights. -/
noncomputable def flowEnergy {E : Type} [Fintype E] (weight current : E → ℝ) : ℝ :=
  ∑ e, current e ^ 2 / weight e

/-- Both oriented coordinates contribute, giving twice the flow energy
for the squared norm of the cropped witness. -/
theorem cropped_norm_sq_eq_twice_energy {E : Type} [Fintype E]
    (weight current : E → ℝ) (positive : ∀ e, 0 < weight e) :
    (∑ e, (croppedCoefficient weight current e true ^ 2 +
      croppedCoefficient weight current e false ^ 2)) = 2 * flowEnergy weight current := by
  rw [flowEnergy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro edge _
  simp [croppedCoefficient, div_pow, Real.sq_sqrt (positive edge).le, two_mul]

/-- The two switch vectors of a closed edge force both local witness
coordinates to vanish. -/
theorem closed_switch_coordinates_zero {forward backward : ℝ}
    (orthogonalSum : forward + backward = 0) (orthogonalDifference : forward - backward = 0) :
    forward = 0 ∧ backward = 0 := by
  constructor <;> linarith

end Qatlib.Concepts.WalkWitness.Certificates
