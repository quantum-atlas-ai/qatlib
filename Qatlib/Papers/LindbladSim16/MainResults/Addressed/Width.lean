/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Plan

@[expose] public section

/-!
# Cost and space bounds for the explicit sparse records

Only the base address, two check bits and the occupied small records
are present. The grid length enters through the existing low-weight
capacity estimate.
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

theorem read_bound (n a : ℕ) : readCost n a ≤ polynomial n a := by
  refine le_trans ?_ (row_bound n a)
  rw [readCost,rowCost]
  omega

/-- The two direct sparse records together fit within the earlier
low-weight capacity bound. -/
theorem base_width (m q r h : ℕ) :
    rawWidth (Option (Fin m)) (Label m q) r h ≤ Truncation.bits m q r h := by
  let L := Nat.clog 2 ((m+1)*(q+1))
  have ha : labels m q ≤ ((m+1)*(q+1))^2 := by
    unfold labels
    simp only [sq]
    ring_nf
    omega
  have hj : Nat.clog 2 (m+1) ≤ L :=
    Nat.clog_mono_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))
  have hs : Nat.clog 2 (labels m q) ≤ 2*L := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm 2 L,pow_mul]
    exact ha.trans (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _)
  rw [rawWidth,space_eq,space_eq,←mul_add,location,location,
    Fintype.card_option,Fintype.card_fin,label_size,Truncation.bits]
  apply Nat.le_succ_of_le
  apply Nat.mul_le_mul_left
  unfold L at *
  omega

theorem record_size (m q : ℕ) :
    Fintype.card (Bool × Option (Fin m) × Label m q) = 2*labels m q := by
  rw [Fintype.card_prod,Fintype.card_bool,label_size]

theorem bits_bound (m q r h : ℕ) :
    bits (Truncation.bypass m q) r h ≤
      2 + Truncation.bits m q r h + h*(2*labels m q+2) := by
  rw [bits,space_eq,record_size]
  exact Nat.add_le_add (Nat.add_le_add_left (base_width _ _ _ _) 2)
    (Nat.mul_le_mul_left _ (width_bound _))

/-- All dependence on data width and the input list lengths outside the
time and precision parameters. -/
def auxiliary (n m q : ℕ) :=
  3*((m+1)*(q+1)) + (2*labels m q+2) + 3*polynomial n (2*labels m q)

theorem finite_charge (n m q r h k u v : ℕ) :
    charge (Truncation.bypass m q) n r h k u v ≤
      k*(h*(2*Nat.clog 2 (r+1) + auxiliary n m q) + 100356 + 6*u + 3*v) := by
  rw [split,record_size]
  have hw := bits_bound m q r h
  rw [Truncation.bits] at hw
  have hb := read_bound n (2*labels m q)
  have hl : Nat.clog 2 ((m+1)*(q+1)) ≤ (m+1)*(q+1) :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hs : denseCost 1 = 24576 := by decide
  rw [hs,auxiliary]
  conv_lhs =>
    rw [mul_comm 6 k,mul_assoc k 6 u,mul_comm 3 k,mul_assoc k 3 v,
      ←mul_add,←mul_add]
  apply Nat.mul_le_mul_left
  linarith only [hw,Nat.mul_le_mul_left h hl,Nat.mul_le_mul_left h hb]

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
