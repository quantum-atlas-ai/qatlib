/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.RelativePower.Series
public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Direct

@[expose] public section

/-!
# Common unitary loads around an oracle-dependent selector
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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Completion
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (Tagged global_sign)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (stage operation)
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

variable {A H : Type} {u v : ℕ}
  [Fintype I] [Fintype J] [Fintype A] [Fintype H]
  [DecidableEq J] [DecidableEq A]
  {G : Ω → J × A → Operator D} {B : J → Matrix A A ℂ} {P : Matrix J J ℂ}
  {j₀ : J} {z : A} {e : J × A ↪ Reg b} {d : Fin D ↪ Reg n}
  {R : Rows D I H} {V : Ω → Gate (J × A) D}

/-- Only the selector may depend on the device instance. The
preparation and its inverse use fixed ordinary gate lists. -/
theorem operation_compiled (hb : Compiles e (select B) u)
    (hp : Compiles e (P ⊗ₖ (1 : Matrix A A ℂ)) v)
    (hg : Compiled Q (fun _ => pair e d) (fun ω => select (G ω)) g) :
    Compiled Q (fun _ => pair e d) (fun ω => operation (G ω) B P) (2*u+v+g) := by
  have ht := Compiled.known Q ((hb.adjoint (compiled_unitary hb)).left d)
  have hh := Compiled.known Q ((hb.mul hp).left d)
  exact (ht.mul (hg.mul hh)).mono (by omega)

/-- The root determining the dilution rotation is shared across
all oracle instances. -/
theorem stage_compiled (hc : Compiled Q (fun _ => pair e d) V g) (hs : R.weight^1 ≤ 4) :
    Compiled Q (fun _ => pair (Native.tape e 1) d) (fun ω => stage R (V ω) 1)
      (1*g+Native.denseCost 1) := by
  have hu := nonnegativePrepare_unitary _ false
    (amplitude_nonneg (dilution_nonneg R 1))
    (amplitude_sq (dilution_nonneg R 1) (dilution_le R hs))
  exact (hc.series 1).fresh (Compiled.known Q ((Native.dense Native.digit (by decide) hu).left d))

/-- Charge all three calls to the stage and both reflections on
the already tagged representation. -/
theorem full_compiled (he : Tagged e j₀ z)
    (hc : Compiled Q (fun _ => pair e d) V g) (hs : R.weight^1 ≤ 4) :
    Compiled Q (fun _ => pair (Native.tape e 1) d)
      (fun ω => full (stage R (V ω) 1) (initial j₀ z 1) (success z 1)) (Native.fullCost g 1) := by
  have hv := stage_compiled hc hs
  have hi := Compiled.known Q (he.initial.left d)
  have hx := Compiled.known Q (he.success.left d)
  have hg := Compiled.known Q ((global_sign e).left d)
  have hh := hg.mul ((((hv.mul hi).mul hv.adjoint).mul hx).mul hv)
  refine (hh.mono (show _ ≤ Native.fullCost g 1 by unfold Native.fullCost; omega)).congr ?_
  intro ω
  rw [Native.source_signs]

end Qatlib.Papers.LindbladSim16.MainResults.Relative
