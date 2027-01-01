/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Operations

@[expose] public section

/-!
# The raw and accepted channels as classical expectations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Refinement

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


open Qatlib.Papers.LindbladSim16.MainResults.Completion

variable {H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]

variable (G : J × A → Operator D) (B : J → Matrix A A ℂ) (P : Matrix J J ℂ)
variable (j₀ : J) (z : A)

/-- The raw channel averages densities over both choices. -/
theorem raw_formula (hB : ∀ j, B j ∈ Matrix.unitaryGroup _ ℂ) (X : Operator D) :
    raw (operation G B P) (j₀,z) X =
      average (prob P j₀) (fun j =>
        average (prob (B j) z) (fun a => density (G (j,a)) X)) := by
  rw [operation,Completion.row,erase_auxiliary (adjoint_unitary (select_unitary _ hB)),raw_eq]
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_prod_type,average,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  rw [entry_before,←density,density_smul,norm_mul,mul_pow,mul_comm,Complex.ofReal_mul,
    smul_smul]
  rfl

/-- On an accepted indicator the amplitudes of conditional choices
add before taking the density. Different purifiers remain incoherent. -/
theorem accepted_formula (X : Operator D) :
    accepted (operation G B P) (j₀,z) (passed z) X =
      average (prob P j₀) (fun j =>
        density (average (prob (B j) z) (fun a => G (j,a))) X) := by
  rw [accepted,average]
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single z]
  · simp only [branch,passed,decide_true,ite_true,entry_pass]
    rw [←density,density_smul]
    rfl
  · intro a _ ha
    simp [branch,passed,ha]
  · simp

end Qatlib.Papers.LindbladSim16.MainResults.Refinement
