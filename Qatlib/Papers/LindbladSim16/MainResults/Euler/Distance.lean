/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.ShortTime
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Growth

@[expose] public section

/-!
# Full diamond error of the short-time map

The small-step proof uses the cancellation estimate. For larger steps the
two norm bounds suffice. The resulting estimate has no step-size cutoff.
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

namespace Spec

variable (S : Spec D m)

theorem step_error {t : ℝ} (ht : 0 ≤ t) (X : Joint D r) :
    (tensorLeft (S.step t) X - tensorLeft (S.flow t ht) X).traceNorm ≤
      2*(t*S.size)^2 * X.traceNorm := by
  by_cases h : t*S.size ≤ 3/2
  · rw [← neg_sub,Matrix.traceNorm_neg]
    exact S.short_error ht h X
  · have hc : 1 + (t*S.size)^2 + 1 ≤ 2*(t*S.size)^2 := by
      nlinarith [show (3/2:ℝ) ≤ t*S.size from le_of_not_ge h]
    refine ((triangle _ _).trans
      (add_le_add (S.step_bound ht X) (S.flow_contraction ht X))).trans ?_
    simpa only [add_mul,one_mul] using
      mul_le_mul_of_nonneg_right hc (Matrix.traceNorm_nonneg X)

/-- Eq. (42) with constant 2, in the full diamond norm at all
nonnegative times, for arbitrary finite numbers of jumps. -/
theorem step_error_diamond {t : ℝ} (ht : 0 ≤ t) :
    finiteDiamondNorm (S.step t - S.flow t ht) ≤
      ENNReal.ofReal (2*(t*S.size)^2) := by
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (by positivity)).mpr ?_
  intro r X
  rw [diamond_tensorLeft_map_sub]
  exact S.step_error ht X

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
