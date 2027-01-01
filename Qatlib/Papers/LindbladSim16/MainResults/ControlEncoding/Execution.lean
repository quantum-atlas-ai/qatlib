/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Network

@[expose] public section

/-!
# Exact call counts after inserting both inverse encodings
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096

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

private theorem channel_equal {S T : QuantumChannel D D} (h : S.map = T.map) : S = T := by
  cases S
  cases T
  cases h
  rfl

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (i : J) (w : A)

/-- The actual amplified gates with E on both sides of each
reflection execute the same channel, with three traversals per segment. -/
theorem execution (k : ℕ) (hp : 0 < R.weight) (hw : R.weight^1 ≤ 4) :
    Executes (Tape J A 1) (encodedRow R i w)
      (run (List.replicate k (simulated R i w hp hw))) k (3*k) := by
  let U := encodedBatch R i w 1
  let a := initial i w 1
  let ok : Tape J A 1 → Bool := success w 1
  have hu := full_unitary (batch_legal R i w hp hw) a ok
  refine ⟨full U a ok,a,hu,3*1,?_,by ring,?_⟩
  · exact full_calls (.parallel (series_calls _ _)
      (.qubit (dilution_nonneg R 1) (dilution_le R hw))) _ _
  · have he : simulated R i w hp hw =
        reduced (full U a ok * encodingFiber (I:=Fin D) a) (fiber_iso hu a) :=
      channel_equal (output R i w hp hw).symm
    rw [he]

variable (z : J × A)

theorem encoded_execution (hc : R.coeff z.1 z.2 = 1) (hg : R.gate z.1 z.2 = 1)
    (hw : R.weight^r ≤ 4) (h k : ℕ) :
    Executes (Tape (Small z.1 r h) (Small z r h) 1) (encoded R z r h)
      (run (List.replicate k (channel R z hc h hw))) k (3*k) := by
  rw [encoded_network R z hc hg]
  exact execution _ _ _ k (compressed_pos R z hc r h) (compressed_le R z h hw)

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
