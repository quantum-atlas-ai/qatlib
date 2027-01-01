/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Uniform

@[expose] public section

/-!
# Physical subregisters in an ordinary binary code
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Proposal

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

open Qatlib.Papers.LindbladSim16.MainResults.Addressed
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair Realized)

variable {A : Type} {u v : ℕ}


open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (timeBits timeCode uniform)

variable {h a c k l : ℕ}

/-- A projection of a codeword occupies the indicated subset of bits. -/
def Reads (e : I ↪ Reg b) (f : J ↪ Reg a) (p : I → J) :=
  ∃ w : Fin a ↪ Fin b, ∀ x i, e x (w i) = f (p x) i

variable {e : I ↪ Reg b} {f : J ↪ Reg a} {d : K ↪ Reg c} {p : I → J} {q' : J → K}

theorem Reads.self (e : I ↪ Reg b) : Reads e e id :=
  ⟨Function.Embedding.refl _,fun _ _ => rfl⟩

theorem Reads.trans (h : Reads e f p) (h' : Reads f d q') :
    Reads e d (fun i => q' (p i)) := by
  obtain ⟨w,h⟩ := h
  obtain ⟨v,h'⟩ := h'
  exact ⟨v.trans w,fun i j => (h _ _).trans (h' _ _)⟩

theorem Reads.first (e : I ↪ Reg b) (f : J ↪ Reg a) :
    Reads (pair e f) e Prod.fst :=
  ⟨⟨fun i => i.castAdd a,fun _ _ h => Fin.ext (congrArg (fun i : Fin (b+a) => i.val) h)⟩,
    fun x i => prefix_read (e x.1) (f x.2) i⟩

theorem Reads.second (e : I ↪ Reg b) (f : J ↪ Reg a) :
    Reads (pair e f) f Prod.snd :=
  ⟨⟨Fin.natAdd b,Fin.natAdd_injective _ _⟩,
    fun x i => suffix_read (e x.1) (f x.2) i⟩

theorem Reads.at_index (e : I ↪ Reg b) (i : Fin h) :
    Reads (many e h) e (fun x => x i) := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    cases i using Fin.cases with
    | zero =>
      obtain ⟨w,hw⟩ := Reads.first e (many e h)
      exact ⟨w,fun x j => hw (x 0,fun k => x k.succ) j⟩
    | succ i =>
      obtain ⟨w,hw⟩ := (Reads.second e (many e h)).trans (ih i)
      exact ⟨w,fun x j => hw (x 0,fun k => x k.succ) j⟩

end Qatlib.Papers.LindbladSim16.MainResults.Proposal
