/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Length
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An explicit uncompressed simulation schedule

A schedule fixes the number of segments and iterations. The unitary
implementation pays three traversals of the multiplexed circuit per
segment. This count does not price a multiplexor as an elementary gate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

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

open Qatlib.Concepts.RawChannelWord.CptpWordBound

/-- A concrete number of segments for total time T and scale s. -/
def segments (s T : ℝ) : ℕ := ⌈T*s / Real.log 2⌉₊ + 1

/-- A concrete number of fresh row circuits in each traversal. -/
def repetitions (k : ℕ) (ε : ℝ) : ℕ := ⌈5*(k:ℝ) / ε⌉₊ + 1

/-- Explicit forward and inverse row-call total for this uncompressed
construction. The data-dependent cost of those calls is separate. -/
def rowCalls (s T ε : ℝ) : ℕ := 3 * segments s T * repetitions (segments s T) ε

theorem segments_pos (s T : ℝ) : 0 < segments s T := Nat.succ_pos _

theorem repetitions_pos (k : ℕ) (ε : ℝ) : 0 < repetitions k ε := Nat.succ_pos _

theorem segments_le (s T : ℝ) :
    T*s ≤ (segments s T : ℝ) * Real.log 2 := by
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).mp
  exact (Nat.le_ceil _).trans (by unfold segments; exact_mod_cast Nat.le_succ _)

theorem repetitions_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    k * (5/(repetitions k ε : ℝ)) ≤ ε := by
  have hp : 0 < (repetitions k ε : ℝ) := by exact_mod_cast repetitions_pos k ε
  have h := (Nat.le_ceil (5*(k:ℝ) / ε)).trans
    (show (⌈5*(k:ℝ) / ε⌉₊ : ℝ) ≤ repetitions k ε by
      unfold repetitions
      exact_mod_cast Nat.le_succ _)
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [(div_le_iff₀ hε).mp h]

/-- Single row duration if k equal segments each use n rows. -/
def interval (T : ℝ) (k n : ℕ) : ℝ := T / k / n

theorem interval_nonneg {T : ℝ} (hT : 0 ≤ T) (k n : ℕ) :
    0 ≤ interval T k n := by
  unfold interval
  positivity

theorem total_time (T : ℝ) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    k * (n*interval T k n) = T := by
  unfold interval
  field_simp

theorem short_interval (T s : ℝ) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (h : T*s ≤ k * Real.log 2) :
    n * (interval T k n * s) ≤ Real.log 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by positivity)
  rw [← mul_assoc (n:ℝ),← mul_assoc,total_time _ hk hn]
  exact h

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
