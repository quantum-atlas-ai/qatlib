/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Track
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Criterion

@[expose] public section

/-!
# Implement a predicate on all row labels and the last qubit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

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


/-- Work bits for the ordered row registers and the dilution bit. -/
def tape (e : I ↪ Reg b) (r : ℕ) := pair (many e r) digit

/-- Addresses of one check bit per row in the final work register. -/
def mask (i : Fin b) (r : ℕ) : Fin r ↪ Fin (space b r+1) :=
  (⟨offset i r,offset_injective i r⟩ : Fin r ↪ Fin (space b r)).trans (Fin.castAddEmb 1)

theorem mask_read (e : I ↪ Reg b) (i : Fin b) (a : (Fin r → I) × Bool) (k : Fin r) :
    tape e r a (mask i r k) = e (a.1 k) i := by
  exact (prefix_read (many e r a.1) (digit a.2) (offset i r k)).trans (offset_read _ _ _ _)

theorem mask_target (e : I ↪ Reg b) (a : (Fin r → I) × Bool) :
    tape e r a (Fin.natAdd (space b r) (0:Fin 1)) = a.2 :=
  suffix_read (many e r a.1) (digit a.2) (0:Fin 1)

variable [Fintype I] [DecidableEq I]

/-- Each predicate read from a designated bit across the entire row word
can be reflected with a quadratic number of elementary gates. -/
theorem check_all (e : I ↪ Reg b) (i : Fin b) (p : I → Bool)
    (h : ∀ x, e x i = p x) (r : ℕ) :
    Compiles (tape e r) (mark (fun a => Circuit.all p a.1 && !a.2)) (256*(r+1)^2) := by
  refine compile_mark _ _ (mask i r) (Fin.natAdd (space b r) (0:Fin 1)) ?_ ?_
  · intro k
    change (offset i r k).castAdd 1 ≠ Fin.natAdd _ 0
    simp [Fin.ext_iff]
    exact (offset i r k).isLt.ne
  · intro a
    simp only [Bool.and_eq_true,all_iff,Bool.not_eq_true',mask_target,mask_read,h]

end Qatlib.Papers.LindbladSim16.MainResults.Native
