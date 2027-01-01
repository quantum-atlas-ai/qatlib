/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Tensor

@[expose] public section

/-!
# Logical regrouping changes no physical wire

Every label equivalence must preserve the actual encoding bit for bit.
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

variable [Fintype I] [Fintype J] {e : I ↪ Reg n} {f : J ↪ Reg n}

theorem Compiles.relabel {U : Matrix I I ℂ} {V : Matrix J J ℂ}
    (hu : Compiles e U g) (p : I ≃ J) (hp : ∀ i, f (p i) = e i)
    (hv : ∀ i j, V (p i) (p j) = U i j) :
    Compiles f V g := by
  obtain ⟨gs,hl,hg,he⟩ := hu
  refine ⟨gs,hl,hg,?_⟩
  ext x y
  obtain ⟨j,rfl⟩ := p.surjective y
  have h := congrArg (fun M : Matrix (Reg n) I ℂ => M x j) he
  rw [packed_column,Matrix.mul_apply] at h
  rw [packed_column,hp,h,Matrix.mul_apply,←p.sum_comp (fun i => pack f x i * V i (p j))]
  simp only [pack,hp,hv]

end Qatlib.Papers.LindbladSim16.MainResults.Native
