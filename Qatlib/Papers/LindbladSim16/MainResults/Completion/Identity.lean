/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Maps

@[expose] public section

/-!
# An amplified channel depends on the raw and accepted maps only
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


variable [Fintype I] [DecidableEq I]

/-- Express the complete amplified channel via two simpler linear maps. -/
theorem output_identity {U : Gate I D} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (z : I) (p : I → Bool) (X : Operator D) :
    let Z := (2:ℂ) • columns (branch U z p)
    let M := 1-Zᴴ*Z
    let N := (2:ℂ) • (1 : Operator D) + M
    raw (full U z p) z X =
      raw U z (M*X*Mᴴ) + accepted U z p (N*X*Nᴴ - M*X*Mᴴ) := by
  intro Z M N
  rw [raw_eq,raw_eq,accepted]
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
    ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : entry (full U z p) a z = entry U a z * (if p a then N else M) :=
    corrected_entry hu z p a
  rw [he,Matrix.conjTranspose_mul]
  cases h : p a <;>
    simp [branch,h,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]

/-- The same two maps suffice even when the work alphabet is changed.
Equality is an identity on all matrices before any norm estimates. -/
theorem same_output [Fintype J] [DecidableEq J] {U : Gate I D} {V : Gate J D}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : V ∈ Matrix.unitaryGroup _ ℂ)
    {z : I} {p : I → Bool} {w : J} {q : J → Bool}
    (hr : raw U z = raw V w) (ha : accepted U z p = accepted V w q) :
    raw (full U z p) z = raw (full V w q) w := by
  have hh := gram_of_map (K:=branch U z p) (L:=branch V w q) ha
  apply LinearMap.ext
  intro X
  rw [output_identity hu,output_identity hv,hr,ha]
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hh]

end Qatlib.Papers.LindbladSim16.MainResults.Completion
