/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Tensor
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Power

@[expose] public section

/-!
# Unitary closure of a common oracle program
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

namespace Compiled

variable [Fintype I] [DecidableEq I] {e : Ω → I ↪ Reg n} {U : Ω → Matrix I I ℂ}

theorem unit (hc : Compiled Q e U g) (ω : Ω) : U ω ∈ Matrix.unitaryGroup _ ℂ := by
  obtain ⟨l,hl,_,he⟩ := hc
  have hu : (run ω l)ᴴ * run ω l = 1 := (unitary ω hl).1
  have hh := congrArg (fun V : Matrix (Reg n) I ℂ => Vᴴ * V) (he ω).symm
  change (pack (e ω) * U ω)ᴴ * (pack (e ω) * U ω) =
    (run ω l * pack (e ω))ᴴ * (run ω l * pack (e ω)) at hh
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (pack (e ω))ᴴ,
    Native.pack_iso,Matrix.one_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ←Matrix.mul_assoc (run ω l)ᴴ,hu,Matrix.one_mul,Native.pack_iso] at hh
  exact Matrix.mem_unitaryGroup_iff'.mpr hh

theorem adjoint (hc : Compiled Q e U g) : Compiled Q e (fun ω => (U ω)ᴴ) g :=
  hc.inverse hc.unit

theorem idle (Q : Device Ω) (e : Ω → I ↪ Reg n) :
    Compiled Q e (fun _ => 1) 0 :=
  ⟨[],by simp [Legal],le_rfl,fun _ => by simp [run]⟩

omit [DecidableEq I] in
theorem congr {V : Ω → Matrix I I ℂ} (hc : Compiled Q e U g)
    (hv : ∀ ω, U ω = V ω) : Compiled Q e V g :=
  funext hv ▸ hc

end Compiled

end Qatlib.Papers.LindbladSim16.MainResults.Relative
