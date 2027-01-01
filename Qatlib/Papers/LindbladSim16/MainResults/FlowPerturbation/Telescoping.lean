/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation.Generator

@[expose] public section

/-!
# Finite-step comparison of two exact Lindblad flows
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

private theorem linear (ht : 0 ≤ t) (X : Joint D r) :
    (tensorLeft (S.flow t ht) X - (X+(t : ℂ) • tensorLeft S.generator X)).traceNorm ≤
      (t*S.speed)^2/2 * X.traceNorm := by
  have hh := (finiteDiamondNorm_le_iff_uniform _ _ _ _
    (show 0 ≤ (t*S.speed)^2/2 by positivity)).mp (S.first_order_diamond ht) r X
  rw [diamond_tensorLeft_map_sub,diamond_tensorLeft_add,tensorLeft_smul] at hh
  exact hh

def remainder := (S.speed^2+T.speed^2)/2

theorem remainder_nonneg : 0 ≤ remainder S T := by unfold remainder; positivity

/-- A single increment costs t times the generator perturbation
plus a quadratic remainder. -/
theorem local_bound (ht : 0 ≤ t) (X : Joint D r) :
    (tensorLeft (S.flow t ht) X - tensorLeft (T.flow t ht) X).traceNorm ≤
      (t*distance S T+t^2*remainder S T)*X.traceNorm := by
  have he : tensorLeft (S.flow t ht) X - tensorLeft (T.flow t ht) X =
      (tensorLeft (S.flow t ht) X - (X+(t : ℂ) • tensorLeft S.generator X)) +
      (t : ℂ) • (tensorLeft S.generator X - tensorLeft T.generator X) +
      -(tensorLeft (T.flow t ht) X - (X+(t : ℂ) • tensorLeft T.generator X)) := by
    rw [smul_sub]
    abel
  have hm : ((t : ℂ) • (tensorLeft S.generator X - tensorLeft T.generator X)).traceNorm ≤
      t*(distance S T*X.traceNorm) := by
    rw [Matrix.traceNorm_smul,Complex.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (generator S T X) ht
  rw [he]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  rw [Matrix.traceNorm_neg]
  refine (add_le_add
    ((Matrix.traceNorm_add_le _ _).trans (add_le_add (linear S ht X) hm))
    (linear T ht X)).trans_eq ?_
  unfold remainder
  ring

/-- Both exact evolutions are channels. There is no exponential
growth factor from applying either one to the propagated error. -/
theorem repeated (ht : 0 ≤ t) (n : ℕ) (X : Joint D r) :
    (tensorLeft (S.flow t ht ^ n) X - tensorLeft (T.flow t ht ^ n) X).traceNorm ≤
      n*(t*distance S T+t^2*remainder S T)*X.traceNorm := by
  induction n with
  | zero => simp [Matrix.traceNorm_zero]
  | succ n ih =>
    let Y := tensorLeft (S.flow t ht ^ n) X
    let Z := tensorLeft (T.flow t ht ^ n) X
    have hz : Z.traceNorm ≤ X.traceNorm := by
      unfold Z
      rw [T.flow_power ht]
      exact T.flow_contraction _ _
    have ha := (S.flow_contraction ht (Y-Z)).trans ih
    have hb := (local_bound S T ht Z).trans (mul_le_mul_of_nonneg_left hz
      (add_nonneg (mul_nonneg ht (distance_nonneg _ _))
        (mul_nonneg (sq_nonneg _) (remainder_nonneg _ _))))
    have he : tensorLeft (S.flow t ht) Y - tensorLeft (T.flow t ht) Z =
        tensorLeft (S.flow t ht) (Y-Z) +
        (tensorLeft (S.flow t ht) Z - tensorLeft (T.flow t ht) Z) := by
      rw [tensorLeft_sub]
      abel
    rw [tensor_step,tensor_step,he]
    exact ((Matrix.traceNorm_add_le _ _).trans (add_le_add ha hb)).trans_eq
      (by rw [Nat.cast_succ]; ring)

end Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation
