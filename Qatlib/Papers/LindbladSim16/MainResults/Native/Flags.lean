/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Mask

@[expose] public section

/-!
# Both reflection signs encoded in the chronological work registers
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


variable [Fintype J] [DecidableEq J] {A : Type} [Fintype A] [DecidableEq A]
variable (j₀ : J) (z : A)

/-- The address code carries two classically determined flags. -/
def address := encode (fun x : J × A => decide (x = (j₀,z))) (passed z)

/-- All row addresses and one final qubit. -/
def registers (r : ℕ) := tape (address j₀ z) r

theorem success_mark (r : ℕ) :
    Compiles (registers j₀ z r) (mark (success z r)) (256*(r+1)^2) :=
  check_all (address j₀ z) (checkBit (Fintype.card (J × A)) 1) (passed z)
    (second_check _ _) r

theorem initial_mark (r : ℕ) :
    Compiles (registers j₀ z r)
      (mark (fun a => decide (a = initial j₀ z r))) (256*(r+1)^2) := by
  let p : J × A → Bool := fun x => decide (x = (j₀,z))
  have hv := check_all (address j₀ z) (checkBit (Fintype.card (J × A)) 0) p
    (first_check _ _) r
  have he : (fun a : Tape J A r => decide (a = initial j₀ z r)) =
      (fun a => Circuit.all p a.1 && !a.2) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,initial,Prod.ext_iff,Bool.and_eq_true,all_iff,
      Bool.not_eq_true',p,funext_iff]
  rw [he]
  exact hv

/-- A single-qubit rotation supplies the global minus sign of the source
amplification circuit on the entire tape. -/
theorem global_mark (r : ℕ) :
    Compiles (registers j₀ z r) (-1) (denseCost 1) := by
  have h : (-1 : Matrix Bool Bool ℂ) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  have hv := (dense digit (by decide) h).right (many (address j₀ z) r)
  have he (K : Type) [DecidableEq K] :
      (1 : Matrix K K ℂ) ⊗ₖ (-1 : Matrix Bool Bool ℂ) = -1 := by
    ext ⟨a,x⟩ ⟨c,y⟩
    rw [Matrix.kronecker_apply,Matrix.one_apply]
    by_cases ha : a=c <;> by_cases hx : x=y <;> simp [ha,hx]
  rw [he] at hv
  exact hv

end Qatlib.Papers.LindbladSim16.MainResults.Native
