/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.PhaseFlip

@[expose] public section

/-!
# Elementary implementation of a reflection specified on valid labels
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


variable [Fintype I] [DecidableEq I]

/-- Reverse the sign of each passing label. -/
def mark (p : I → Bool) : Matrix I I ℂ := Matrix.diagonal (fun i => sign (p i))

/-- The support of a logical projector may be read off the selected
physical control bits and the false value of the dilution bit. -/
theorem compile_mark (e : I ↪ Reg N) (p : I → Bool)
    (w : Fin r ↪ Fin N) (t : Fin N) (ht : ∀ i, w i ≠ t)
    (hp : ∀ x, p x = true ↔ (∀ i, e x (w i) = true) ∧ e x t = false) :
    Compiles e (mark p) (256*(r+1)^2) := by
  obtain ⟨gs,hl,hg,he⟩ := phase_flip w t ht
  refine ⟨gs,hl,hg,?_⟩
  ext x i
  have h := he (e i)
  have hs : (noWorkPrefixAnd (fun k => e i (controls w t k)) r && !e i t) = p i := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,Bool.not_eq_true',controls_and,hp]
  rw [hs] at h
  rw [packed_column,mark,Matrix.mul_diagonal]
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,pack,mul_comm]
    using congrFun h x

omit [Fintype I] in
/-- Reflection convention of the source circuit, with the global
minus sign pulled out. -/
theorem mark_eq (p : I → Bool) :
    mark p = -ReflectionAbout (Matrix.diagonal (fun i => if p i then (1:ℂ) else 0)) := by
  ext i j
  by_cases h : i = j
  · subst j
    cases hp : p i <;> norm_num [mark,ReflectionAbout,hp,sign]
  · simp [mark,ReflectionAbout,h]

end Qatlib.Papers.LindbladSim16.MainResults.Native
