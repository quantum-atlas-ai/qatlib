/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Series

@[expose] public section

/-!
# Extract the same flag bit from each encoded row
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


/-- Position of bit i in every block of the work register. -/
def offset (i : Fin b) : (r : ℕ) → Fin r → Fin (space b r)
  | 0 => Fin.elim0
  | r+1 => Fin.cases (i.castAdd (space b r)) (fun k => Fin.natAdd b (offset i r k))

theorem offset_injective (i : Fin b) (r : ℕ) : Function.Injective (offset i r) := by
  induction r with
  | zero => exact Function.injective_of_subsingleton _
  | succ r ih =>
    intro x y h
    cases x using Fin.cases <;> cases y using Fin.cases
    · rfl
    · rename_i k
      change i.castAdd (space b r) = Fin.natAdd b (offset i r k) at h
      simp [Fin.ext_iff] at h
      omega
    · rename_i k
      change Fin.natAdd b (offset i r k) = i.castAdd (space b r) at h
      simp [Fin.ext_iff] at h
      omega
    · simp only [offset] at h
      exact congrArg Fin.succ (ih ((Fin.natAdd_injective _ _) h))

theorem offset_read (e : I ↪ Reg b) (i : Fin b) (x : Fin r → I) (j : Fin r) :
    many e r x (offset i r j) = e (x j) i := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    rw [many_split]
    cases j using Fin.cases with
    | zero =>
      simp only [offset]
      exact prefix_read (e (x 0)) (many e r (fun k => x k.succ)) i
    | succ j =>
      simp only [offset]
      exact (suffix_read (e (x 0)) (many e r (fun k => x k.succ)) (offset i r j)).trans
        (ih (fun k => x k.succ) j)

theorem all_iff (ok : I → Bool) (x : Fin r → I) :
    Circuit.all ok x = true ↔ ∀ i, ok (x i) = true := by
  induction r with
  | zero => simp [Circuit.all]
  | succ r ih =>
    rw [Circuit.all,Bool.and_eq_true,ih]
    rw [Fin.forall_fin_succ (P:=fun i => ok (x i) = true)]

end Qatlib.Papers.LindbladSim16.MainResults.Native
