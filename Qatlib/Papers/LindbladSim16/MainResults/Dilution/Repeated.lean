/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Dilution.Fixed
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Encoded repetitions with fixed angles and explicit lookup counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Dilution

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

open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

set_option synthInstance.maxSize 4096

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- The fixed-angle implementation still uses only three traversals
of the same h selection layers per segment, with E on both sides. -/
theorem fixed_execution (hc : R.coeff z.1 z.2 = 1) (hg : R.gate z.1 z.2 = 1)
    (hw : R.weight^r ≤ 4) (h k : ℕ) :
    Executes (Tape (Small z.1 r h) (Small z r h) 1) (encoded R z r h)
      (run (List.replicate k (fixed R z hc hw h))) k (3*k) := by
  let U := fixedBatch R z r h
  let a := initial (vacant z.1 r h) (vacant z r h) 1
  let ok := success (J:=Small z.1 r h) (vacant z r h) 1
  have hu := full_unitary (fixed_unitary R z hc hw h) a ok
  refine ⟨full U a ok,a,hu,3*1,?_,by ring,rfl⟩
  rw [encoded_network R z hc hg]
  exact full_calls (.parallel (series_calls _ _)
    (.qubit (dilution_nonneg R r) (dilution_le R hw))) _ _

variable (L : Lists D m q) {T ε : ℝ}

/-- Physical program at all times, retaining the original amplitude
on the last qubit of every amplified segment. -/
def program (hT : 0 ≤ T) (ε : ℝ) : QuantumChannel D D :=
  let k := segments L.scale T
  let a := allowance k ε
  let n := iterations a
  let t := interval T k n
  let R := L.rows t
  let hs := short_interval T L.scale (segments_pos L.scale T) (iterations_pos a)
    (segments_le L.scale T)
  let hw := L.short_weight (interval_nonneg hT k n) n hs
  run (List.replicate k (fixed R (bypass m q) (identity_branch L t) hw (slots a)))

theorem compare_program (hT : 0 ≤ T) (he : 0 < ε) :
    finiteDiamondNorm ((program L hT ε).map - (simulate L hT ε).map) ≤
      ENNReal.ofReal (5*ε/16) := by
  let k := segments L.scale T
  let a := allowance k ε
  let n := iterations a
  let t := interval T k n
  have hk := segments_pos L.scale T
  have ha : 0 < a := allowance_pos hk he
  have ht : 0 ≤ t := interval_nonneg hT k n
  have hs := short_interval T L.scale hk (iterations_pos a) (segments_le L.scale T)
  have hw := L.short_weight ht n hs
  have h₀ := discarded L ht hs (show 0 < a/32 by positivity)
  have h₁ := fixed_close (L.rows t) (bypass m q) (identity_branch L t) hw
    (show 0 ≤ a/32 by positivity) h₀
  have h₂ := replicate_bound (by positivity) h₁ k
  rw [simulate,schedule,run_replicate]
  refine h₂.trans (ENNReal.ofReal_le_ofReal ?_)
  have hh : 0 < (k:ℝ) := by exact_mod_cast hk
  change (k:ℝ)*(10*(min ε 1/k/32)) ≤ 5*ε/16
  rw [show (k:ℝ)*(10*(min ε 1/k/32)) = 5*min ε 1/16 by field_simp; ring]
  linarith only [min_le_left ε (1:ℝ)]

end Qatlib.Papers.LindbladSim16.MainResults.Dilution
