/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Lift
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Concat

@[expose] public section

/-!
# Actual gate counts for tensoring two logical programs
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

namespace Compiles

variable [Fintype I] [Fintype J] {e : I ↪ Reg n}
  {U : Matrix I I ℂ}

theorem left [DecidableEq J] (hc : Compiles e U g) (f : J ↪ Reg b) :
    Compiles (pair e f) (U ⊗ₖ (1 : Matrix J J ℂ)) g := by
  refine hc.lift (Equiv.prodComm J I) (fun j => prefixBits n (f j))
    (fun _ => prefix_place _ _) (fun _ _ => rfl) ?_
  intro a c
  exact mul_comm _ _

theorem right [DecidableEq J] (hc : Compiles e U g) (f : J ↪ Reg b) :
    Compiles (pair f e) ((1 : Matrix J J ℂ) ⊗ₖ U) g :=
  hc.lift (Equiv.refl (J × I)) (fun j => suffix n (f j))
    (fun _ => suffix_place _ _) (fun _ _ => rfl) (fun _ _ => rfl)

/-- One program on each factor, with the gate counts added. -/
theorem tensor [DecidableEq I] [DecidableEq J] {f : J ↪ Reg b} {V : Matrix J J ℂ}
    {h : ℕ} (hu : Compiles e U g) (hv : Compiles f V h) :
    Compiles (pair e f) (U ⊗ₖ V) (g+h) := by
  have hs := (hu.left f).mul (hv.right e)
  rwa [←Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul] at hs

end Compiles

end Qatlib.Papers.LindbladSim16.MainResults.Native
