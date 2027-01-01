/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Reference
public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionFlow
import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupKmsMixing

@[expose] public section

/-!
# Integral equation on the joint system

Integrating the finite system equation in each reference block permits
trace estimates with no reference-dependent comparison of norms.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Euler

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open MeasureTheory

variable {D m r : ℕ}

/-- The extension of a complex-linear system map as a linear map. -/
def extend (T : Module.End ℂ (Operator D)) : Module.End ℂ (Joint D r) where
  toFun := tensorLeft T
  map_add' X Y := by
    apply block_ext
    intro a b
    rw [block_map,map_add,map_add,map_add,block_map,block_map]
  map_smul' c X := by
    apply block_ext
    intro a b
    rw [block_map,map_smul,map_smul,RingHom.id_apply,map_smul,block_map]

theorem extend_apply (T : Module.End ℂ (Operator D)) (X : Joint D r) :
    extend T X = tensorLeft T X := rfl

namespace Spec

variable (S : Spec D m)

/-- Evolve each reference block at any real time. Only the nonnegative
part of this trajectory is used as a channel. -/
def trajectory (X : Joint D r) (t : ℝ) : Joint D r :=
  fun i j => lindbladSemigroup S.model t (block i.2 j.2 X) i.1 j.1

theorem trajectory_block (a b : Fin r) (X : Joint D r) (t : ℝ) :
    block a b (S.trajectory X t) = lindbladSemigroup S.model t (block a b X) := rfl

theorem trajectory_flow (X : Joint D r) {t : ℝ} (ht : 0 ≤ t) :
    S.trajectory X t = tensorLeft (S.flow t ht) X := rfl

theorem trajectory_continuous (X : Joint D r) : Continuous (S.trajectory X) := by
  apply continuous_matrix
  intro i j
  have h : Continuous (fun t => lindbladSemigroup S.model t (block i.2 j.2 X)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_lindbladSemigroup _ _ t).continuousAt
  exact h.matrix_elem i.1 j.1

theorem velocity_continuous (X : Joint D r) :
    Continuous (fun t => tensorLeft S.generator (S.trajectory X t)) :=
  (extend S.generator).continuous_of_finiteDimensional.comp (S.trajectory_continuous X)

theorem trajectory_integral (X : Joint D r) (t : ℝ) :
    S.trajectory X t - X = ∫ u in (0 : ℝ)..t, tensorLeft S.generator (S.trajectory X u) := by
  apply block_ext
  intro a b
  rw [map_sub,trajectory_block,flow_integral]
  let L := ((block (D := D) a b).restrictScalars ℝ).toContinuousLinearMap
  exact L.intervalIntegral_comp_comm ((S.velocity_continuous X).intervalIntegrable 0 t)

theorem velocity_integral (X : Joint D r) (t : ℝ) :
    tensorLeft S.generator (S.trajectory X t) - tensorLeft S.generator X =
      ∫ u in (0 : ℝ)..t, tensorLeft S.generator
        (tensorLeft S.generator (S.trajectory X u)) := by
  rw [← extend_apply,← extend_apply,← map_sub,S.trajectory_integral]
  let L := ((extend (r := r) S.generator).restrictScalars ℝ).toContinuousLinearMap
  exact (L.intervalIntegral_comp_comm ((S.velocity_continuous X).intervalIntegrable 0 t)).symm

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
