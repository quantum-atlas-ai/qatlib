/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Basic

@[expose] public section

/-!
# Composition, inversion and identity for compiled subspace operations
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

variable {I : Type} [Fintype I] {e : I ↪ Reg n}

namespace Compiles

variable {U V : Matrix I I ℂ}

theorem mul {h : ℕ} (hu : Compiles e U g) (hv : Compiles e V h) :
    Compiles e (U*V) (g+h) := by
  obtain ⟨gs,hl,hg,he⟩ := hu
  obtain ⟨ks,hk,hs,hr⟩ := hv
  refine ⟨ks++gs,(reflectionLegal_append _ _).mpr ⟨hk,hl⟩,?_,?_⟩
  · rw [List.length_append]; omega
  · rw [reflectionProgramMatrix_append,Matrix.mul_assoc,hr,←Matrix.mul_assoc,he,Matrix.mul_assoc]

variable [DecidableEq I]

theorem identity (e : I ↪ Reg n) : Compiles e 1 0 := by
  exact ⟨[],by simp [reflectionLegal],le_rfl,by simp [reflectionProgramMatrix]⟩

/-- Closing the logical subspace under the forward action of a unitary
also gives exact adjoint semantics there. -/
theorem adjoint (hu : Compiles e U g) (ha : U ∈ Matrix.unitaryGroup _ ℂ) :
    Compiles e Uᴴ g := by
  obtain ⟨gs,hl,hg,he⟩ := hu
  refine ⟨reflectionAdjoint gs,reflectionAdjoint_legal _ hl,by simpa using hg,?_⟩
  have hi : (reflectionProgramMatrix gs)ᴴ * reflectionProgramMatrix gs = 1 :=
    (reflectionProgramMatrix_unitary _ hl).1
  have hm : reflectionProgramMatrix gs * (pack e * Uᴴ) = pack e := by
    rw [←Matrix.mul_assoc,he,Matrix.mul_assoc,show U*Uᴴ = 1 from ha.2,Matrix.mul_one]
  rw [reflectionAdjoint_matrix _ hl,←hm,←Matrix.mul_assoc,hi,Matrix.one_mul,hm]

end Compiles

end Qatlib.Papers.LindbladSim16.MainResults.Native
