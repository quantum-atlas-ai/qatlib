/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Stability
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Full diamond transfer between the physical uncut and encoded programs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError

variable (L : Lists D m q) {a T ε : ℝ} {k : ℕ}

/-- The same short-step count is used on both sides. Both channels
include amplification and the complete ancillary trace. -/
theorem compare_steps (ht : 0 ≤ t) (ha : 0 < a) (hu : a ≤ 1)
    (hs : iterations a * (t*L.scale) ≤ Real.log 2) :
    finiteDiamondNorm ((short L ht hs (a/32)).map -
      (segment L ht (L.short_weight ht (iterations a) hs)).map) ≤
      ENNReal.ofReal (11*a/10) := by
  have hh := iterations_bound ha
  rw [show 5/(iterations a : ℝ) = 5*(1/(iterations a : ℝ)) by ring] at hh
  have hb : 1/(iterations a : ℝ)+4*(a/32) ≤ 1 := by linarith only [hh,hu]
  refine (compare_segment L ht (iterations_pos a) hs
    (show 0 < a/32 by positivity) hb).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show 6/(iterations a : ℝ) = 6*(1/(iterations a : ℝ)) by ring]
  linarith only [hh]

theorem stages (hT : 0 ≤ T) (hk : 0 < k) (hs : T*L.scale ≤ k * Real.log 2)
    (ha : 0 < a) (hu : a ≤ 1) :
    finiteDiamondNorm ((schedule L hT hk hs a).map -
      (execute L hT hk (iterations_pos a) hs).map) ≤ ENNReal.ofReal (k*(11*a/10)) := by
  have hx := compare_steps L (interval_nonneg hT k (iterations a)) ha hu
    (short_interval _ _ hk (iterations_pos a) hs)
  rw [execute,run_replicate]
  exact replicate_bound (by positivity) hx k

/-- Full diamond error caused by compressing the physical amplified
circuit, including all segments and the final traces. -/
theorem replacement_error (hT : 0 ≤ T) (he : 0 < ε) :
    let k := segments L.scale T
    let a := allowance k ε
    finiteDiamondNorm ((simulate L hT ε).map -
      (execute L hT (segments_pos L.scale T) (iterations_pos a) (segments_le _ _)).map) ≤
      ENNReal.ofReal (11*ε/10) := by
  intro k a
  have hk := segments_pos L.scale T
  refine (stages L hT hk (segments_le _ _) (allowance_pos hk he)
    (allowance_one hk he)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hh : 0 < (k:ℝ) := by exact_mod_cast hk
  change (k:ℝ)*(11*(min ε 1 / k)/10) ≤ _
  rw [show (k:ℝ)*(11*(min ε 1 / k)/10) = 11*min ε 1/10 by field_simp]
  linarith only [min_le_left ε (1:ℝ)]

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
