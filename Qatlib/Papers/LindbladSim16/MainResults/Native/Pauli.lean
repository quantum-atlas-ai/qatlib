/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Phase
public import Qatlib.Foundations.Information.States.PureStateMath.QubitPauli

@[expose] public section

/-!
# The exact phased Pauli convention of Equations 5 and 6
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


open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The four Pauli matrices on the Boolean target wire. -/
def letter (k : Fin 4) := relabelGate boolEquivFin2.symm (pauliMatrix k)

theorem letter_unitary (k : Fin 4) : letter k ∈ Matrix.unitaryGroup _ ℂ := by
  apply (relabelGate_mem_unitaryGroup _ _).mpr
  fin_cases k
  · exact one_mem _
  · exact QubitPauli.pauliX_unitary
  · exact QubitPauli.pauliY_unitary
  · exact QubitPauli.pauliZ_unitary

/-- The phase is part of the supplied gate. Coefficients may therefore be
nonnegative as in the paper. -/
def phased (d : Fin D ≃ Reg n) (θ : ℝ) (s : Fin n → Fin 4) :=
  Complex.exp (θ * Complex.I) • string d (fun i => letter (s i))

theorem phased_string (d : Fin D ≃ Reg n) (θ : ℝ) (s : Fin n → Fin 4) :
    IsString d (phased d θ s) := by
  refine ⟨fun i => letter (s i),_,fun _ => letter_unitary _,?_,rfl⟩
  rw [Complex.star_def,←Complex.exp_conj,←Complex.exp_add]
  simp

theorem pauli_tables (d : Fin D ≃ Reg n) (L : Lists D m q)
    (hh : ∀ i, ∃ θ s, L.energy.gate i = phased d θ s)
    (hj : ∀ j i, ∃ θ s, (L.jumps j).gate i = phased d θ s) :
    ProductLists d L := by
  constructor
  · intro i
    obtain ⟨θ,s,h⟩ := hh i
    rw [h]; exact phased_string _ _ _
  · intro j i
    obtain ⟨θ,s,h⟩ := hj j i
    rw [h]; exact phased_string _ _ _

end Qatlib.Papers.LindbladSim16.MainResults.Native
