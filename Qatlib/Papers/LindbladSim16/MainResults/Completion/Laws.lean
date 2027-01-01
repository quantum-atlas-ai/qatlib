/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Columns

@[expose] public section

/-!
# Equality of the two maps under arbitrary preparation phases
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Completion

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


variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
variable {R : Rows D J A} {j₀ : J} {z : A}
variable {B P : Matrix (J × A) (J × A) ℂ}


variable {B' P' : Matrix (J × A) (J × A) ℂ}
  (G : J × A → Operator D)

/-- All raw branches have the same densities once the final auxiliary
unitary is removed. -/
theorem raw_same (hu : B ∈ Matrix.unitaryGroup _ ℂ)
    (hv : B' ∈ Matrix.unitaryGroup _ ℂ)
    (hb : IndicatorLaw R z B) (hp : PurifierLaw R j₀ z P)
    (hb' : IndicatorLaw R z B') (hp' : PurifierLaw R j₀ z P') :
    raw (row G B P) (j₀,z) = raw (row G B' P') (j₀,z) := by
  rw [row,row,erase_auxiliary (adjoint_unitary hu),erase_auxiliary (adjoint_unitary hv),
    raw_eq,raw_eq]
  apply LinearMap.ext
  intro X
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [raw_before G hb hp,raw_before G hb' hp']
  apply phase_free
  rw [norm_mul,norm_mul,hb,hb',hp,hp']

/-- The relative phases on each indicator column cancel in the success
amplitude. A possible row phase cancels in its density. -/
theorem accepted_same (hb : IndicatorLaw R z B) (hp : PurifierLaw R j₀ z P)
    (hb' : IndicatorLaw R z B') (hp' : PurifierLaw R j₀ z P') :
    accepted (row G B P) (j₀,z) (passed z) =
      accepted (row G B' P') (j₀,z) (passed z) := by
  apply LinearMap.ext
  intro X
  simp only [accepted,MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl ?_
  rintro ⟨j,a⟩ _
  by_cases h : a=z
  · subst a
    simp only [branch,passed,decide_true,ite_true]
    rw [accepted_entry G hb hp,accepted_entry G hb' hp']
    have he : ∀ b, star (B (j,b) (j,z)) * B (j,b) (j,z) =
        star (B' (j,b) (j,z)) * B' (j,b) (j,z) :=
      fun b => same_mass ((hb j (j,b)).trans (hb' j (j,b)).symm)
    simp only [he]
    exact phase_free ((hp _).trans (hp' _).symm) _ _
  · simp [branch,passed,h]

end Qatlib.Papers.LindbladSim16.MainResults.Completion
