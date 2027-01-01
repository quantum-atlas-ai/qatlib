/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TwoWord.Layers
public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Width

@[expose] public section

/-!
# Logarithmic address width including all duplicated control fields
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TwoWord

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

/-- Binary width for the input list dimensions, allowing empty lists. -/
def length (m q : ℕ) := Nat.clog 2 ((m+1)*(q+1))

theorem size (m q : ℕ) : Fintype.card (Token m q) ≤ 6*((m+1)*(q+1)) := by
  rw [card]
  ring_nf
  omega

theorem index_bound (m q : ℕ) : indexBits m q ≤ 3+length m q := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact (size m q).trans (Nat.mul_le_mul (by decide) (Nat.le_pow_clog one_lt_two _))

private theorem address (m q : ℕ) :
    Nat.clog 2 (Fintype.card (Record m q)) ≤ 1+2*length m q := by
  have hu : labels m q ≤ ((m+1)*(q+1))^2 := by
    unfold labels
    simp only [sq]
    ring_nf
    omega
  apply Nat.clog_le_of_le_pow
  rw [pow_add,pow_one,mul_comm 2 (length _ _),pow_mul]
  change Fintype.card (Bool × Option (Fin m) × Label m q) ≤ _
  rw [Addressed.record_size]
  exact Nat.mul_le_mul_left _ (hu.trans (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _))

/-- For one traversal, each selector needs at most the displayed
number of bits in addition to the original low-weight registers. -/
theorem entry_bound (m q : ℕ) : entryBits m q ≤ 23+8*length m q := by
  have ht := index_bound m q
  have ha := address m q
  simp only [entryBits,space_eq]
  omega

/-- The cost of the larger control representation stays linear in
the cutoff and logarithmic in the input sizes and the step count. -/
theorem width (m q r h : ℕ) :
    bits m q r h ≤ 3+h*(2*Nat.clog 2 (r+1)+11*length m q+23) := by
  rw [bits,space_eq]
  have hs := Addressed.base_width m q r h
  have he := Nat.mul_le_mul_left h (entry_bound m q)
  rw [Truncation.bits] at hs
  unfold length at *
  linarith only [hs,he]

end Qatlib.Papers.LindbladSim16.MainResults.TwoWord
