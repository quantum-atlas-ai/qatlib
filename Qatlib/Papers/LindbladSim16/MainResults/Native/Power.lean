/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Discard
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Track

@[expose] public section

/-!
# Unconditional repeated channels with discard deferred to the end

The fresh environment of every repetition remains available to be
traced out together. The power identity holds as a linear map.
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


variable [Fintype I] [DecidableEq I] (U : Gate I D) (z : I)

/-- The entries of the unmeasured series are the ordered products of
the entries of single stages. -/
theorem series_entry (x : Fin r → I) :
    entry (series U r) x (fun _ => z) = word (fun a => entry U a z) x := by
  have h := series_branch U z (fun _ => true) x
  have hp : Circuit.all (fun _ => true) x = true := (all_iff _ _).mpr (fun _ => rfl)
  rw [show branch U z (fun _ => true) = (fun a => entry U a z) from rfl] at h
  simpa only [branch,hp,ite_true] using h

theorem initialized_slice (a : I) :
    slice (U * encodingFiber (I:=Fin D) z) a = entry U a z := by
  ext i j
  exact fiber_action U z (a,i) j

theorem series_power (r : ℕ) :
    Circuit.discard (series U r * encodingFiber (I:=Fin D) (fun _ => z)) =
      Circuit.discard (U * encodingFiber (I:=Fin D) z) ^ r := by
  have he : slice (series U r * encodingFiber (I:=Fin D) (fun _ => z)) =
      word (n:=r) (slice (U * encodingFiber (I:=Fin D) z)) := by
    funext x
    exact (initialized_slice (series U r) (fun _ => z) x).trans ((series_entry U z x).trans
      (congrArg (fun K => word K x) (funext (initialized_slice U z)).symm))
  rw [Circuit.discard,Circuit.discard,kraus_power,he]

/-- A single physical gate list with clean initialization and one final
unconditional discard implements the full repeated channel. -/
theorem realize_power (d : Fin D ≃ Reg n) (e : I ↪ Reg b)
    (hc : Compiles (pair e d.toEmbedding) U g) (k : ℕ) :
    Realized d (space b k) (Circuit.discard (U * encodingFiber (I:=Fin D) z)^k)
      (space b k + k*g) := by
  rw [←series_power]
  exact realize_code d (many e k) (hc.series k) _

end Qatlib.Papers.LindbladSim16.MainResults.Native
