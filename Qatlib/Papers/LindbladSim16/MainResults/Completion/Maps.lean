/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Result

@[expose] public section

/-!
# Two completely positive maps determine the amplified output channel

One map keeps every label and the other only successful labels. The
identity holds for arbitrary work registers and unitaries. It removes
any dependence on the chosen unitary completion of prepared columns.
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

/-- The unnormalized map of all successful branches. -/
def accepted (U : Gate I D) (z : I) (p : I → Bool) :=
  MatrixMap.of_kraus (branch U z p) (branch U z p)

/-- The map that forgets the success test. -/
def raw (U : Gate I D) (z : I) := Circuit.discard (U * encodingFiber (I:=Fin D) z)

theorem raw_eq (U : Gate I D) (z : I) :
    raw U z = MatrixMap.of_kraus (fun a => entry U a z) (fun a => entry U a z) := by
  rw [raw,Circuit.discard,funext (Native.initialized_slice U z)]

/-- The output amplitude on an individual label before squaring. -/
theorem amplified_entry {U : Gate I D} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (z : I) (p : I → Bool) (a : I) :
    let Z := (2:ℂ) • columns (branch U z p)
    let M := 1-Zᴴ*Z
    entry (full U z p) a z = (2:ℂ) • branch U z p a + entry U a z * M := by
  intro Z M
  have hb : indicator D p * (U * encodingFiber (I:=Fin D) z) = (1/2:ℂ) • Z := by
    rw [indicator_columns]
    unfold Z
    rw [smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]
  have he := amplify_columns hu (encodingFiber_isIsometry z) (indicator_projector _ _) hb
  ext i j
  have h := congrArg (fun B : Matrix (I × Fin D) (Fin D) ℂ => B (a,i) j) he
  change (full U z p * encodingFiber (I:=Fin D) z) (a,i) j =
    (Z + (U * encodingFiber (I:=Fin D) z : Matrix (I × Fin D) (Fin D) ℂ) * M) (a,i) j at h
  rw [fiber_action,Matrix.add_apply,Matrix.mul_apply] at h
  simp only [fiber_action] at h
  rw [entry,Matrix.add_apply,Matrix.mul_apply]
  exact h

/-- The amplified Kraus branch factors into an ordinary branch and a
right-hand correction depending only on the pass indicator. -/
theorem corrected_entry {U : Gate I D} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (z : I) (p : I → Bool) (a : I) :
    let Z := (2:ℂ) • columns (branch U z p)
    let M := 1-Zᴴ*Z
    entry (full U z p) a z = entry U a z * (if p a then (2:ℂ) • 1 + M else M) := by
  intro Z M
  rw [amplified_entry hu]
  cases h : p a <;> simp [branch,h,Matrix.mul_smul,Matrix.mul_add,Z,M]

end Qatlib.Papers.LindbladSim16.MainResults.Completion
