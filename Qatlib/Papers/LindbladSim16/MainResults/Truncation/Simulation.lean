/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Schedule
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A compressed simulation for every positive tolerance

The tolerance is capped at one and split among the segments. The
cutoff controls amplitudes at one thirty-second of the segment allowance.
All error statements use the full diamond norm.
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

/-- Error allocated to one segment. -/
def allowance (k : ℕ) (ε : ℝ) := min ε 1 / k

theorem allowance_pos {k : ℕ} {ε : ℝ} (hk : 0 < k) (he : 0 < ε) :
    0 < allowance k ε := by
  unfold allowance
  positivity

theorem allowance_one {k : ℕ} {ε : ℝ} (hk : 0 < k) (he : 0 < ε) :
    allowance k ε ≤ 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact (div_le_self (le_min he.le zero_le_one) hk').trans (min_le_right _ _)

/-- The finite cutoff in terms of the desired accuracy of one segment. -/
theorem slots_size {a : ℝ} (ha : 0 < a) (h₁ : a ≤ 1) :
    (slots a : ℝ) ≤ 11*(8+1+Real.log (32768/a^2) /
      Real.log (1 + Real.log (32768/a^2)/8)) := by
  have h := cutoff_bound (show 0 < a/32 by positivity)
  have hb : (a/32)^2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  rw [min_eq_left hb,show 32 / (a/32)^2 = 32768/a^2 by field_simp; ring] at h
  exact h

variable (L : Lists D m q)

/-- The actual compressed channel, including all reflected calls and
all discards, with parameters chosen from time and error. -/
def simulate {T : ℝ} (hT : 0 ≤ T) (ε : ℝ) : QuantumChannel D D :=
  schedule L hT (segments_pos L.scale T) (segments_le L.scale T)
    (allowance (segments L.scale T) ε)

/-- A full simulation guarantee using the low-weight row construction.
No assumption on the number of jumps relative to the dimension is needed. -/
theorem simulate_bound {T ε : ℝ} (hT : 0 ≤ T) (he : 0 < ε) :
    finiteDiamondNorm ((simulate L hT ε).map - L.spec.flow T hT) ≤ ENNReal.ofReal ε := by
  have hk := segments_pos L.scale T
  refine (schedule_bound L hT hk (segments_le _ _) (allowance_pos hk he)
    (allowance_one hk he)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [allowance,mul_div_cancel₀ _ (show (segments L.scale T : ℝ) ≠ 0 by positivity)]
  exact min_le_left _ _

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
