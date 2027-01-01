/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QuerySelector.Phase

@[expose] public section

/-!
# Products, adjoints and scalar phases on one reusable work register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QuerySelector

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic (Seen)
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Test layout budget cost)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {D m l d : ℕ} {v : Fin D ≃ Reg n} {d₀ : I ↪ Reg b} {ctrl : I → Bool}
  {U V : Ω → Operator D}

/-- Compile a selected matrix for one Boolean condition. The
ordinary and query costs refer to a single physical instruction list. -/
def Conditioned [Fintype I] [DecidableEq I] (Q : Device Ω) (v : Fin D ≃ Reg n)
    (e : I ↪ Reg b) (ctrl : I → Bool) (a : ℕ) (U : Ω → Operator D) (g : ℕ) :=
  Compiled Q (fun _ => pair (layout Q e n a) v.toEmbedding)
    (fun ω => select (fun i => if ctrl i then U ω else 1)) g

namespace Conditioned

variable [Fintype I] [DecidableEq I]

theorem mono (hu : Conditioned Q v d₀ ctrl a U g) (hh : g ≤ h) :
    Conditioned Q v d₀ ctrl a U h :=
  Compiled.mono hu hh

theorem identity (Q : Device Ω) (v : Fin D ≃ Reg n) (d₀ : I ↪ Reg b)
    (ctrl : I → Bool) (a : ℕ) :
    Conditioned Q v d₀ ctrl a (fun _ => 1) 0 := by
  apply (Compiled.idle Q (fun _ => pair (layout Q d₀ n a) v.toEmbedding)).congr
  intro ω
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases he : i=j <;> simp [select,Matrix.one_apply,he]

theorem inverse (hu : Conditioned Q v d₀ ctrl a U g) :
    Conditioned Q v d₀ ctrl a (fun ω => (U ω)ᴴ) g := by
  apply (Compiled.adjoint hu).congr
  intro ω
  rw [select_conjTranspose]
  apply congrArg select
  funext i
  cases ctrl i <;> simp

theorem mul (hu : Conditioned Q v d₀ ctrl a U g) (hv : Conditioned Q v d₀ ctrl a V h) :
    Conditioned Q v d₀ ctrl a (fun ω => U ω * V ω) (g+h) := by
  apply (Compiled.mul hu hv).congr
  intro ω
  rw [select_mul]
  exact congrArg select (funext fun i => by cases ctrl i <;> simp)

theorem phased (hu : Conditioned Q v d₀ ctrl a U g) (ht : Test Ω d₀ v ctrl a) (z : ℂ) :
    Conditioned Q v d₀ ctrl a (fun ω => coefficientPhase z • U ω) (cost Q b n a+g) := by
  apply ((phase Q ht z).mul hu).congr
  intro ω
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Matrix.diagonal_mul]
  by_cases he : i=j
  · subst j
    cases hc : ctrl i <;> simp [select,hc,rotation]
  · simp [select,he]

end Conditioned

end Qatlib.Papers.LindbladSim16.MainResults.QuerySelector
