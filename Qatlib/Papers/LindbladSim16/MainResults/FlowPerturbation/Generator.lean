/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation.Products

@[expose] public section

/-!
# Uniform reference-system continuity of the generator
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation

open Matrix hiding gram
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Collision

variable {D m r : ℕ} {t η : ℝ} (S T : Spec D m)

/-- The cost of perturbing the Hamiltonian and the labeled jumps.
Both the positive and the negative Kraus contributions are included. -/
def distance := 2*‖S.ham-T.ham‖ + 2*jumps S T

theorem distance_nonneg : 0 ≤ distance S T := by
  have hj : 0 ≤ jumps S T := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  unfold distance
  positivity

private theorem difference (X : Joint D r) :
    tensorLeft S.generator X - tensorLeft T.generator X =
      ((S.drift-T.drift) ⊗ₖ (1 : Operator r)) * X +
        X * ((S.drift-T.drift)ᴴ ⊗ₖ (1 : Operator r)) +
        (tensorLeft (gain S.jump) X - tensorLeft (gain T.jump) X) := by
  rw [S.generator_reference,T.generator_reference]
  apply block_ext
  intro a b
  simp only [map_add,map_sub,block_left,block_right,conjTranspose_sub,
    Matrix.sub_mul,Matrix.mul_sub]
  abel

theorem generator (X : Joint D r) :
    (tensorLeft S.generator X - tensorLeft T.generator X).traceNorm ≤
      distance S T * X.traceNorm := by
  rw [difference]
  refine ((Matrix.traceNorm_add_le _ _).trans (add_le_add
    ((Matrix.traceNorm_add_le _ _).trans (add_le_add (left_bound _ _) (right_bound _ _)))
    (gain_error S T X))).trans ?_
  unfold distance
  linarith only [mul_le_mul_of_nonneg_right (drift_error S T) (Matrix.traceNorm_nonneg X)]

/-- Full diamond bound, valid also for arbitrarily large perturbations. -/
theorem diamond :
    finiteDiamondNorm (S.generator-T.generator) ≤ ENNReal.ofReal (distance S T) := by
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (distance_nonneg S T)).mpr ?_
  intro r X
  rw [diamond_tensorLeft_map_sub]
  exact generator S T X

end Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation
