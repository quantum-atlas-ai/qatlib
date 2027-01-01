/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Segment
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Register
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Gaps
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Explicit compressed simulation at an arbitrary target time

Both integer parameters are fixed from the prescribed segment error.
The squared tail target accounts for the change from probabilities to
state-vector amplitudes.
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

open Qatlib.Concepts.RawChannelWord.CptpWordBound

/-- Euler count for one compressed segment with error allowance ε. -/
def iterations (ε : ℝ) := repetitions 1 (ε/2)

/-- Maximum number of occupied slots in the compressed control register. -/
def slots (ε : ℝ) := cutoff (ε/32)

theorem iterations_pos (ε : ℝ) : 0 < iterations ε := repetitions_pos _ _

theorem iterations_bound {ε : ℝ} (hε : 0 < ε) : 5/(iterations ε : ℝ) ≤ ε/2 := by
  simpa only [Nat.cast_one,one_mul,iterations] using repetitions_le 1
    (show 0 < ε/2 by positivity)

theorem iterations_size {ε : ℝ} (hε : 0 < ε) :
    (iterations ε : ℝ) ≤ 10/ε+2 := by
  unfold iterations repetitions
  rw [Nat.cast_add,Nat.cast_one,mul_one]
  rw [show 10/ε = 5/(ε/2) by ring]
  linarith only [Nat.ceil_lt_add_one (show (0:ℝ) ≤ 5/(ε/2) by positivity)]

variable (L : Lists D m q)

theorem segment_accuracy {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (h₁ : ε ≤ 1)
    (hs : iterations ε * (t*L.scale) ≤ Real.log 2) :
    finiteDiamondNorm ((short L ht hs (ε/32)).map -
      L.spec.flow (iterations ε * t) (by positivity)) ≤ ENNReal.ofReal ε := by
  have hh := iterations_bound hε
  rw [show 5/(iterations ε : ℝ) = 5*(1/(iterations ε : ℝ)) by ring] at hh
  refine (short_error L ht (iterations_pos ε) hs (show 0 < ε/32 by positivity) ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · linarith only [hh,h₁]
  · linarith only [iterations_bound hε]

/-- The physical channel of k independently initialized segments. -/
def schedule {T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : 0 < k)
    (hs : T*L.scale ≤ k * Real.log 2) (ε : ℝ) : QuantumChannel D D :=
  run (List.replicate k (short L (interval_nonneg hT k (iterations ε))
    (short_interval _ _ hk (iterations_pos ε) hs) (ε/32)))

theorem schedule_bound {T ε : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : 0 < k)
    (hs : T*L.scale ≤ k * Real.log 2) (hε : 0 < ε) (h₁ : ε ≤ 1) :
    finiteDiamondNorm ((schedule L hT hk hs ε).map - L.spec.flow T hT) ≤
      ENNReal.ofReal (k*ε) := by
  let n := iterations ε
  let t := interval T k n
  have ht : 0 ≤ t := interval_nonneg hT _ _
  have h := short_interval T L.scale hk (iterations_pos ε) hs
  let C := short L ht h (ε/32)
  let E := L.spec.channel (n*t) (by positivity)
  have hc : finiteDiamondNorm (C.map - E.map) ≤ ENNReal.ofReal ε :=
    segment_accuracy L ht hε h₁ h
  have hd := replicate_bound hε.le hc k
  have he : E.map ^ k = L.spec.flow T hT := by
    change L.spec.flow (n*t) (by positivity) ^ k = _
    rw [L.spec.flow_power]
    apply LinearMap.ext
    intro X
    change lindbladSemigroup L.spec.model (k*(n*interval T k n)) X =
      lindbladSemigroup L.spec.model T X
    rw [total_time T hk (iterations_pos ε)]
  rw [he] at hd
  exact hd

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
