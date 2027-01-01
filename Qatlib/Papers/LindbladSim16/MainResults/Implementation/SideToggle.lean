/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlled flag permutation on the shared selector layout

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open Qatlib.Papers.LindbladSim16.MainResults.Native (sign)
open Padding
variable {D n d b l m : ℕ} {A : Operator D} {γ : ℝ}
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)
open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Access Test positions)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)
open Qatlib.Papers.LindbladSim16.MainResults.Native (pair)
variable {Ω I J : Type} {Q : Device Ω} {v : Fin D ≃ Reg n}
  {U : Ω → Ports D} {P : Ω → Plane D} {x : Ω × I → Fin (2*D)}
  {S B : Signals (Ω × I)} {g k a : ℕ}
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Format Input device plane)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
variable {d₀ : I ↪ Reg b} {ctrl : I → Bool}


namespace TwoSides

/-- The address permutation is a coherently controlled system bit flip. -/
theorem switch_select [DecidableEq I] (D : ℕ) (p : I → Bool) :
    permMatrix (controlled (D:=D) p) =
      select (fun i => if p i then permMatrix (switch (D:=D)) else 1) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    cases hp : p i <;> simp [controlled,hp,select,permMatrix,Matrix.one_apply]
  · simp [controlled,h,select,permMatrix]

/-- The controlled bit flip can be inserted before any signed word without
increasing its scratch space. -/
theorem toggle_program [Fintype I] [DecidableEq I] (Q : Device Ω)
    (ht : Test Ω d₀ (wires v) ctrl a) :
    Compiled Q (fun _ => pair (SlotLogic.layout Q d₀ (n+1) a) (wires v).toEmbedding)
      (fun _ => select (fun i => if ctrl i then permMatrix (switch (D:=D)) else 1))
      (SlotLogic.cost Q b (n+1) a) := by
  have h := (Net.known Q (computed ht)).mono
    (show a+1 ≤ SlotLogic.budget Q (n+1) a by unfold SlotLogic.budget; omega)
  have hh := QueryPermutation.permutation (σ:=fun _ : Ω => controlled (D:=D) ctrl)
    (fun _ => involution D ctrl) h
  simp only [switch_select] at hh
  exact (QueryPermutation.system hh).mono (by unfold SlotLogic.cost; omega)

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
