/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Star.Repeat

@[expose] public section

/-!
# Physical durations and divergent joint rates in Equations 2 and 3

The total evolution cost is measured in Hamiltonian time. Both limits
concern a fixed positive duration of the simulated process.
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

open Filter

variable {N : ℕ}

/-- Total time under J along the circuit in Figure 1. -/
def duration (t : ℝ) (N : ℕ) := N * Real.sqrt (t/N)

/-- Effective ratio of the J time to the simulated time in one step. -/
def rate (t : ℝ) (N : ℕ) := Real.sqrt (t/N) / (t/N)

theorem duration_eq (ht : 0 ≤ t) (hN : 0 < N) :
    duration t N = Real.sqrt (N*t) := by
  unfold duration
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

theorem rate_eq (ht : 0 < t) (hN : 0 < N) :
    rate t N = Real.sqrt (N/t) := by
  unfold rate
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

theorem duration_limit (ht : 0 < t) : Tendsto (duration t) atTop atTop := by
  have h : Tendsto (fun N : ℕ => Real.sqrt (N*t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ht)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN using (duration_eq ht.le hN).symm

theorem rate_limit (ht : 0 < t) : Tendsto (rate t) atTop atTop := by
  have h : Tendsto (fun N : ℕ => Real.sqrt (N/t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const ht)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN using (rate_eq ht hN).symm

end Qatlib.Papers.LindbladSim16.MainResults.Star
