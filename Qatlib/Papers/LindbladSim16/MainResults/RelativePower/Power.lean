/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.RelativePower.Output

@[expose] public section

/-!
# Physical repeated evolution in one common program
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Relative

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

variable {Q : Device Ω}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit (Gate)
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (appendData appendData_pair prefixBits prefix_place suffix suffix_place many many_cons space)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding

variable {D m : ℕ}

variable [Fintype I] [DecidableEq I] (d : Fin D ≃ Reg n) (e : I ↪ Reg b)
  {U : Ω → Gate I D}

/-- All ancillas start at zero. Preparing the initial label
takes at most one ordinary flip per work wire. -/
theorem realize (hc : Compiled Q (fun _ => pair e d.toEmbedding) U g) (z : I) :
    Realized Q d b (fun ω => Circuit.discard (U ω * encodingFiber (I:=Fin D) z)) (b+g) := by
  obtain ⟨gs,hl,hg,hi⟩ := Native.initial_word d (e z)
  obtain ⟨l,hk,hb,hu⟩ := hc
  refine ⟨native Q gs++l,legal_append.mpr ⟨native_legal hl,hk⟩,?_,
    fun ω => discard_image d e z hi ω (U ω) (hu ω)⟩
  rw [account,List.length_append]
  exact Nat.add_le_add (by simpa [native] using hg) hb

/-- Defer every partial trace to the end. The total count includes
all independent ancillary initializations and all device calls. -/
theorem realize_power (hc : Compiled Q (fun _ => pair e d.toEmbedding) U g)
    (z : I) (k : ℕ) :
    Realized Q d (space b k)
      (fun ω => Circuit.discard (U ω * encodingFiber (I:=Fin D) z)^k)
      (space b k + k*g) := by
  simp only [←Native.series_power]
  exact realize d (many e k) (hc.series k) (fun _ => z)

end Qatlib.Papers.LindbladSim16.MainResults.Relative
