/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Moderate
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Network

@[expose] public section

/-!
# Explicit position bits for the ordered sparse inputs

An unused record has position r and the given blank label. Every actual
position is below r. The numerical value of a position is stored bit by
bit, independently of the input coefficients or the time grid.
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

/-- Little-endian bits for a bounded integer. -/
def binary (r : ℕ) : Fin r ↪ Reg (Nat.clog 2 r) where
  toFun i j := i.val.testBit j.val
  inj' := by
    intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < Nat.clog 2 r
    · exact congrFun h ⟨j,hj⟩
    · have hr : r ≤ 2^j := (Nat.le_pow_clog one_lt_two r).trans
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hj))
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hr),
        Nat.testBit_lt_two_pow (y.isLt.trans_le hr)]

/-- A binary numbering needed only for the small original label alphabet. -/
def alphabet (I : Type) [Fintype I] : I ↪ Reg (Nat.clog 2 (Fintype.card I)) :=
  (Fintype.equivFin I).toEmbedding.trans (binary _)

/-- Position r marks an unused slot, leaving 0 through r-1 for real ones. -/
def sentinel (z : I) (r : ℕ) : Option (Fin r × I) ↪ Fin (r+1) × I where
  toFun x := match x with
    | none => (Fin.last r,z)
    | some (i,a) => (i.castSucc,a)
  inj' := by
    rintro (_|⟨i,a⟩) (_|⟨j,c⟩) h
    · rfl
    · have he : r = j.val := congrArg (fun p => p.1.val) h
      omega
    · have he : i.val = r := congrArg (fun p => p.1.val) h
      omega
    · have he : i.val = j.val := congrArg (fun p => p.1.val) h
      have hv : a = c := congrArg Prod.snd h
      rw [Fin.ext he,hv]

variable [Fintype I]

/-- Bits of one time and its original label. -/
def location (I : Type) [Fintype I] (r : ℕ) :=
  Nat.clog 2 (r+1) + Nat.clog 2 (Fintype.card I)

/-- Exact address of a possible active location. -/
def record (z : I) (r : ℕ) : Option (Fin r × I) ↪ Reg (location I r) :=
  (sentinel z r).trans (pair (binary _) (alphabet I))

/-- The original active positions in increasing order, followed by blank
slots. The position and label widths are added once for each record. -/
def sparse [DecidableEq I] (z : I) (r h : ℕ) :
    Small z r h ↪ Reg (space (location I r) h) :=
  (⟨Truncation.encode,Truncation.encode_injective⟩ :
    Small z r h ↪ (Fin h → Option (Fin r × I))).trans (many (record z r) h)

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
