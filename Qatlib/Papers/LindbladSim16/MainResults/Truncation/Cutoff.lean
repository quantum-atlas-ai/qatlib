/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Bound
public import Qatlib.Concepts.Circuit.Synthesis.RandCompile.ChannelBudget.QspSimulation

@[expose] public section

/-!
# An explicit logarithmic cutoff for the amplitude loss

The library's factorial estimate is used as a scalar inequality. Its
accuracy argument is squared so that taking a square root gives an
amplitude guarantee.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.QspSimulation.Achievability

/-- Cutoff chosen to control the discarded squared mass by η². -/
def cutoff (η : ℝ) := jaCount 8 (η^2)

theorem cutoff_pos (η : ℝ) : 1 ≤ cutoff η :=
  (show 1 ≤ 4 by decide).trans (jaCount_ge_four _ _)

/-- An explicit size bound exhibiting the logarithm divided by a
logarithm of a logarithm in Eq. (105). -/
theorem cutoff_bound {η : ℝ} (hη : 0 < η) :
    (cutoff η : ℝ) ≤ 11 * (8 + 1 + Real.log (32 / min (η^2) 1) /
      Real.log (1 + Real.log (32 / min (η^2) 1) / 8)) := by
  have h := jaCount_shape_upper 8 (η^2) ⟨by norm_num,by positivity⟩
  simpa only [cutoff,jaIdealShape,max_eq_left (show (1:ℝ) ≤ 8 by norm_num)] using h

theorem cutoff_accuracy {η : ℝ} (hη : 0 < η) :
    4*4^(cutoff η) / ((cutoff η).factorial : ℝ) ≤ η^2 := by
  have h := jaCount_tail 8 (η^2) ⟨by norm_num,by positivity⟩
  rw [Real.rpow_natCast,Real.rpow_natCast] at h
  have he (k : ℕ) :
      (4:ℝ)*8^k / (2^k * k.factorial) = 4*4^k / k.factorial := by
    rw [show (8:ℝ) = 2*4 by norm_num,mul_pow]
    field_simp
  rw [he] at h
  exact h.trans (div_le_self (sq_nonneg η) (by norm_num))

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
