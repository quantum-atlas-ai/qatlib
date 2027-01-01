/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Polynomial

@[expose] public section

/-!
# Count a simultaneous check of many address bits and the dilution qubit

The result uses a controlled single-bit phase with no borrowed workspace.
The prescribed gates are charged as actual elementary instructions.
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


/-- Minus sign only upon simultaneous acceptance. -/
def sign (a : Bool) : ℂ := if a then -1 else 1

/-- The target dilution bit passes on false. -/
def testGate : Matrix Bool Bool ℂ := Matrix.diagonal (fun a => sign (!a))

theorem test_unitary : testGate ∈ Matrix.unitaryGroup _ ℂ :=
  diagonal_unit _ (fun a => by cases a <;> simp [sign])

theorem test_action (p a : Bool) :
    ApplyGate (if p then testGate else 1) (Ket a) = sign (p && !a) • Ket a := by
  funext y
  cases a <;> cases p <;> cases y <;>
    simp [ApplyGate,testGate,sign,Matrix.mulVec,dotProduct,
      Qatlib.Foundations.PureStateMath.Ket]

/-- List all selected control wires and use the target only as padding
outside the active range. -/
def controls (w : Fin r ↪ Fin N) (t : Fin N) (k : ℕ) :=
  if h : k < r then w ⟨k,h⟩ else t

theorem controls_and (w : Fin r ↪ Fin N) (t : Fin N) (x : Reg N) :
    noWorkPrefixAnd (fun k => x (controls w t k)) r = true ↔ ∀ i, x (w i) = true := by
  rw [noWorkPrefixAnd,List.all_eq_true]
  constructor
  · intro h i
    simpa only [controls,dite_eq_left i.isLt] using h i.val (List.mem_range.mpr i.isLt)
  · intro h k hk
    have hn := List.mem_range.mp hk
    simpa only [controls,dite_eq_left hn] using h ⟨k,hn⟩

/-- Controlled sign on a single dilution bit, checked on all basis states. -/
theorem phase_flip (w : Fin r ↪ Fin N) (t : Fin N) (ht : ∀ i, w i ≠ t) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧ gs.length ≤ 256*(r+1)^2 ∧
      ∀ x : Reg N, reflectionProgramMatrix gs *ᵥ Ket x =
        sign (noWorkPrefixAnd (fun k => x (controls w t k)) r && !x t) • Ket x := by
  have hi : Set.InjOn (controls w t) (Set.Iio r) := by
    intro i (hi : i < r) j (hj : j < r) h
    rw [controls,controls,dite_eq_left hi,dite_eq_left hj] at h
    exact congrArg Fin.val (w.injective h)
  have hd (i : ℕ) (h : i < r) : controls w t i ≠ t := by
    rw [controls,dite_eq_left h]
    exact ht _
  obtain ⟨gs,hl,hg,he⟩ := noWork_multi_control_wire_table r _ _ hi hd _ test_unitary
  refine ⟨gs,hl,hg,?_⟩
  intro x
  have hx := he x (Ket (x t))
  rw [run_reflectionCompile,multiWireState_ket,test_action,multiWireState_smul,
    multiWireState_ket] at hx
  exact hx

end Qatlib.Papers.LindbladSim16.MainResults.Native
