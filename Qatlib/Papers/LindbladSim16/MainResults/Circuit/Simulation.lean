/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Plan

@[expose] public section

/-!
# An explicit uncompressed implementation at all requested times

Each segment is a physical channel produced by the controlled data
unitaries, the two reflections and discarding its own ancillas. The full
diamond estimate makes no claim about a compressed gate count.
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

variable (L : Lists D m q)

/-- Physically execute k equal segments, each with n fresh ancillary
registers and one dilution qubit. -/
def execute {T : ℝ} (hT : 0 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hs : T*L.scale ≤ k * Real.log 2) : QuantumChannel D D :=
  run (List.replicate k (segment L (interval_nonneg hT k n)
    (L.short_weight (interval_nonneg hT k n) n (short_interval _ _ hk hn hs))))

/-- Physical-channel error, with the exact target time and explicit
dependence on both loop counts. -/
theorem execute_bound {T : ℝ} (hT : 0 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hs : T*L.scale ≤ k * Real.log 2) :
    finiteDiamondNorm ((execute L hT hk hn hs).map - L.spec.flow T hT) ≤
      ENNReal.ofReal (k * (5 / (n:ℝ))) := by
  let t := interval T k n
  have ht : 0 ≤ t := interval_nonneg hT _ _
  have h := short_interval T L.scale hk hn hs
  let C := segment L ht (L.short_weight ht n h)
  let E := L.spec.channel (n*t) (by positivity)
  have h₁ : finiteDiamondNorm (C.map - E.map) ≤ ENNReal.ofReal (5/(n:ℝ)) :=
    segment_short L ht hn h
  have h₂ := replicate_bound (by positivity) h₁ k
  have he : E.map ^ k = L.spec.flow T hT := by
    change L.spec.flow (n*t) (by positivity) ^ k = _
    rw [L.spec.flow_power]
    apply LinearMap.ext
    intro X
    change lindbladSemigroup L.spec.model (k*(n*interval T k n)) X =
      lindbladSemigroup L.spec.model T X
    rw [total_time T hk hn]
  rw [he] at h₂
  exact h₂

/-- The circuit with all integer loop counts fixed by the input data. -/
def implementation {T : ℝ} (hT : 0 ≤ T) (ε : ℝ) : QuantumChannel D D :=
  execute L hT (segments_pos L.scale T) (repetitions_pos (segments L.scale T) ε)
    (segments_le L.scale T)

/-- All times and all positive error tolerances, including zero input
size, in the full diamond norm with the original m jumps. -/
theorem implementation_bound {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    finiteDiamondNorm ((implementation L hT ε).map - L.spec.flow T hT) ≤
      ENNReal.ofReal ε :=
  (execute_bound L hT (segments_pos L.scale T)
    (repetitions_pos (segments L.scale T) ε) (segments_le L.scale T)).trans
      (ENNReal.ofReal_le_ofReal (repetitions_le _ hε))

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
