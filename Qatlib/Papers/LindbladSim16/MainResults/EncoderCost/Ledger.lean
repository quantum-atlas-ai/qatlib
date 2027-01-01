/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.EncoderCost.Row

@[expose] public section

/-!
# Gate and workspace ledger for repetitions of the encoded amplifier
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.EncoderCost

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass lookup Small)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (access records LabelPair)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable {b c n k g D m q r h : ℕ} {t : ℝ}

set_option synthInstance.maxSize 4096

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (Tagged global_sign)

variable {u : ℕ} (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : ProductLists d L)

/-- The initialization includes a fresh dilution qubit and all
sparse control, record, check and temporary wires for every segment. -/
def workspace (m q r h k : ℕ) := k*(TwoWord.bits m q r h+1)

/-- Ordinary one-qubit and CNOT allowance with the encoder charged
on the same basis in the forward and reverse directions. -/
def charge (n m q r h k u : ℕ) := workspace m q r h k +
  k*fullCost (2*u+h*TwoWord.price n m q) 1

theorem cost_eq (n m q r h k u : ℕ) :
    charge n m q r h k u = k*(TwoWord.bits m q r h+1+
      3*h*TwoWord.price n m q+4*denseCost 1+2048+6*u) := by
  unfold charge workspace fullCost
  ring

/-- Separate the six encoder calls from the address and selection
cost. The repeated layout uses all k workspaces until the final trace. -/
theorem allowance (n m q r h k u : ℕ) :
    charge n m q r h k u ≤
      k*(h*(2*Nat.clog 2 (r+1)+11*TwoWord.length m q+23+
        3*(TwoWord.slope*((m+1)*(q+1))*(n+TwoWord.length m q+1)))+
        4*denseCost 1+2052+6*u) := by
  rw [cost_eq]
  apply Nat.mul_le_mul_left
  have hs := Nat.mul_le_mul_left (3*h) (TwoWord.price_bound n m q)
  linarith only [hs,TwoWord.width m q r h]

include hp in
/-- The amplitude amplification identity is applied after compiling
both basis changes on the entire encoded address space. -/
theorem channel (he : Fits L t r h u) (hs : (L.rows t).weight^r ≤ 4) (k : ℕ) :
    Realized d (workspace m q r h k)
      ((Truncation.channel (L.rows t) (bypass m q) rfl h hs).map^k)
      (charge n m q r h k u) :=
  power _ d (TwoWord.tagged L t r h) (input L d hp he)
    (Truncation.compressed_pos (L.rows t) (bypass m q) rfl r h)
    (Truncation.compressed_le (L.rows t) (bypass m q) h hs) k

end Qatlib.Papers.LindbladSim16.MainResults.EncoderCost
