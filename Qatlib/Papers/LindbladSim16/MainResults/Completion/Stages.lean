/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Identity

@[expose] public section

/-!
# Composition of raw and accepted maps under independent controls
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


variable [Fintype I] [DecidableEq I] (U : Gate I D) (z : I) (p : I → Bool)

theorem raw_series (r : ℕ) :
    raw (series U r) (fun _ => z) = raw U z ^ r :=
  Native.series_power U z r

theorem accepted_series (r : ℕ) :
    accepted (series U r) (fun _ => z) (Circuit.all p) = accepted U z p ^ r := by
  rw [accepted,accepted,kraus_power,funext (series_branch U z p)]

variable [Fintype J] [DecidableEq J] (V : Gate J D) (w : J) (q : J → Bool)

omit [DecidableEq I] [DecidableEq J] in
theorem stack (K : I → Operator D) (L : J → Operator D) :
    MatrixMap.of_kraus (fun a : I × J => L a.2 * K a.1) (fun a => L a.2 * K a.1) =
    (MatrixMap.of_kraus L L : Module.End ℂ (Operator D)) *
      (MatrixMap.of_kraus K K : Module.End ℂ (Operator D)) := by
  apply LinearMap.ext
  intro X
  rw [Module.End.mul_apply]
  have he {H : Type} [Fintype H] (M : H → Operator D) (Y : Operator D) :
      MatrixMap.of_kraus M M Y = ∑ j, M j * Y * (M j)ᴴ := by
    simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]
  rw [he,he K,map_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem raw_fresh : raw (fresh U V) (z,w) = raw V w * raw U z := by
  rw [raw_eq,raw_eq,raw_eq,←stack]
  have he : (fun a => entry (fresh U V) a (z,w)) =
      fun a => entry V a.2 w * entry U a.1 z := by
    funext x
    rcases x with ⟨i,j⟩
    exact fresh_entry _ _ _ _ _ _
  rw [he]

theorem accepted_fresh :
    accepted (fresh U V) (z,w) (fun a => p a.1 && q a.2) =
      accepted V w q * accepted U z p := by
  rw [accepted,accepted,accepted,←stack]
  have he : branch (fresh U V) (z,w) (fun a => p a.1 && q a.2) =
      fun x => branch V w q x.2 * branch U z p x.1 := by
    funext x
    rcases x with ⟨i,j⟩
    exact fresh_branch _ _ _ _ _ _ i j
  rw [he]

end Qatlib.Papers.LindbladSim16.MainResults.Completion
