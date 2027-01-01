/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Cutoff

@[expose] public section

/-!
# Reduce the general precision cost to two ordinary preparation budgets

The bound on the implemented circuit keeps both prices additive. The
remaining polynomial multiplies the exact logarithmic factor in Remark 3.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Addressed

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (lookup Small vacant)

variable {c h k : ℕ} {A : Type}

variable {s t ε : ℝ}

/-- Input polynomial for the elementary overhead of all non-preparation
operations in a compressed segment. -/
def multiplier (n m q : ℕ) := 451*(22 + auxiliary n m q)+100356

private theorem overhead_bound (n m q : ℕ) (ht : 1 ≤ t*s)
    (he : 0 < ε) (hu : ε ≤ 1) (hx : 1 < Real.log (t*s/ε)) :
    let k := segments s t
    let a := Truncation.allowance k ε
    let r := Truncation.iterations a
    let h := Truncation.slots a
    (k:ℝ) * ((h:ℝ)*(2*(Nat.clog 2 (r+1):ℝ)+auxiliary n m q)+100356) ≤
      4*(multiplier n m q:ℝ)*factor (t*s) ε := by
  intro k a r h
  let L := Real.log (t*s/ε)
  have hp : 0 < L := zero_lt_one.trans hx
  have hl : 0 < Real.log L := Real.log_pos hx
  have hL : 1 ≤ L := hx.le
  have hp' := zero_lt_one.trans_le ht
  have hk : (k:ℝ) ≤ 4*(t*s) := segment_count ht
  have hv : 1 ≤ L^2/Real.log L := (one_le_div hl).mpr
    ((Real.log_le_sub_one_of_pos hp).trans
      ((sub_le_self _ zero_le_one).trans (le_self_pow₀ hL (by norm_num))))
  have hg : (Nat.clog 2 (r+1):ℝ) ≤ 11*L := grid_bound ht he hu hx
  have hc : 2*(Nat.clog 2 (r+1):ℝ)+auxiliary n m q ≤ (22+auxiliary n m q)*L := by
    linarith only [hg,mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (auxiliary n m q))]
  have hh : (h:ℝ) ≤ 451*(L/Real.log L) := slot_bound ht he hu hx
  have hy := mul_le_mul hh hc (by positivity) (by positivity)
  refine (mul_le_mul hk (add_le_add hy
    (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 100356) hv)) (by positivity)
    (by positivity)).trans_eq ?_
  unfold multiplier factor L
  push_cast
  ring

/-- The explicit additional price is six uses of the indicator
preparation and three uses of the row preparation per segment. -/
theorem priced (n m q u v : ℕ) (ht : 1 ≤ t*s)
    (he : 0 < ε) (hu : ε ≤ 1) (hx : 1 < Real.log (t*s/ε)) :
    let k := segments s t
    let a := Truncation.allowance k ε
    let r := Truncation.iterations a
    let h := Truncation.slots a
    (charge (Truncation.bypass m q) n r h k u v : ℝ) ≤
      4*(multiplier n m q:ℝ)*factor (t*s) ε + k*(6*(u:ℝ)+3*v) := by
  intro k a r h
  refine (Nat.cast_le.mpr (finite_charge n m q r h k u v)).trans ?_
  push_cast
  have hb := overhead_bound n m q ht he hu hx
  change (k:ℝ) * ((h:ℝ)*(2*(Nat.clog 2 (r+1):ℝ)+auxiliary n m q)+100356) ≤ _ at hb
  linarith only [hb]

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
