/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Star.Column
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Length
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Distance

@[expose] public section

/-!
# One-step diamond error for the Figure 1 channel

For long times use only contractivity. This removes a small-step
hypothesis from the final accuracy and limit statements.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Star

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m : ℕ} {t : ℝ}

open Qatlib.Concepts.RawChannelWord.CptpWordBound

variable (S : Spec D m)


private theorem scalar {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    (2+4*x^3)*(4*x^3)+2*(x^2)^2 ≤ 26*x^3 := by
  have hp := pow_nonneg hx 3
  have h := pow_le_one₀ hx hu (n:=3)
  linarith only [mul_le_mul_of_nonneg_left h hp,mul_le_mul_of_nonneg_left hu hp]

/-- Diamond distance ≤ 26(t times the size)^(3/2) for a single step. -/
theorem single_bound (ht : 0 ≤ t) :
    finiteDiamondNorm ((channel S t).map - S.flow t ht) ≤
      ENNReal.ofReal (26*root S t ^ 3) := by
  have hx := root_nonneg S t
  by_cases hs : t*S.size ≤ 1
  · have hc := discard_diamond (iso S t) (column_error S ht hs)
    rw [reduce_estimate S ht] at hc
    change finiteDiamondNorm ((channel S t).map - S.step t) ≤ _ at hc
    refine (diamond_triangle _ _ _ (by positivity) (by positivity) hc
      (S.step_error_diamond ht)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [←root_sq S ht]
    exact scalar hx (Real.sqrt_le_one.mpr hs)
  · have hu : 1 ≤ root S t := Real.one_le_sqrt.mpr (le_of_not_ge hs)
    have hb : 1+1 ≤ 26*root S t ^ 3 := by linarith only [one_le_pow₀ hu (n:=3)]
    refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (by positivity)).mpr ?_
    intro r X
    rw [diamond_tensorLeft_map_sub]
    refine ((triangle _ _).trans (add_le_add
      (channel_raw_contraction (channel S t) r X) (S.flow_contraction ht X))).trans ?_
    simpa only [add_mul,one_mul] using
      mul_le_mul_of_nonneg_right hb (Matrix.traceNorm_nonneg X)

end Qatlib.Papers.LindbladSim16.MainResults.Star
