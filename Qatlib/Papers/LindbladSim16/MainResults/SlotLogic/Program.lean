/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Controlled
public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Matrix

@[expose] public section

/-!
# One physical gate list implementing a controlled sparse word
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SlotLogic

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic (Net source price)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open scoped Classical

variable {D d m : ℕ} {v : Fin D ≃ Reg n} {U : Ω → Ports D} {P : Ω → Plane D}
  {x y : Ω × I → Fin D}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {d₀ : I ↪ Reg b} {ctrl : I → Bool}

/-- Ordinary Boolean work may depend on the control register but
must be certified on every logical input and every query instance. -/
def Test (Ω : Type) (d₀ : I ↪ Reg b) (v : Fin D ≃ Reg n) (ctrl : I → Bool) (a : ℕ) :=
  Wires.Net (source Ω (pair d₀ v.toEmbedding)) {fun z => ctrl z.2.1} a

private theorem input (Ω : Type) (d₀ : I ↪ Reg b) (v : Fin D ≃ Reg n) :
    bits (fun z : Ω × I × Fin D => v z.2.2) ⊆ source Ω (pair d₀ v.toEmbedding) :=
  Boolean.second_bits (e:=d₀) (f:=v.toEmbedding) (x:=Prod.snd) Set.subset_union_left

private theorem constants (Ω : Type) (d₀ : I ↪ Reg b) (v : Fin D ≃ Reg n) :
    Constants (source Ω (pair d₀ v.toEmbedding)) :=
  fun b => .inr ⟨b,rfl⟩

theorem Access.output (h : Access Q v U P) (ht : Test Ω d₀ v ctrl a) (c : Shade n) :
    Net Q (source Ω (pair d₀ v.toEmbedding))
      (bits (fun z => pair d₀ v.toEmbedding (move ctrl U v c z.1 z.2))) (budget Q n a) := by
  have hr := h.route (x:=fun z : Ω × I × Fin D => z.2.2) (p:=fun z : Ω × I × Fin D => ctrl z.2.1)
    (constants _ d₀ v) (input _ d₀ v) ht c
  apply hr.keep.right
  refine Boolean.pair_bits (x:=fun z : Ω × I × Fin D => move ctrl U v c z.1 z.2) ?_ Set.subset_union_right
  exact (Boolean.first_bits (e:=d₀) (f:=v.toEmbedding) (x:=Prod.snd)
    Set.subset_union_left).trans Set.subset_union_left

/-- Total number of ordinary gates and full XOR calls. -/
def cost (Q : Device Ω) (b n a : ℕ) :=
  6*(cellPrice*budget Q n a)+4*(2+(b+n)+budget Q n a)+1

/-- All work wires count in the physical code. -/
def layout (Q : Device Ω) (d₀ : I ↪ Reg b) (n a : ℕ) :=
  Wires.pad d₀ (QueryPermutation.workspace (b+n) (budget Q n a))

/-- The same program works on every device instance and returns
the data and all ancillas to their declared code subspace. -/
theorem Access.program [Fintype I] [DecidableEq I] (h : Access Q v U P)
    (ht : Test Ω d₀ v ctrl a) (c : Shade n) (side : Bool) :
    Compiled Q (fun _ => pair (layout Q d₀ n a) v.toEmbedding)
      (fun ω => select (fun i => if ctrl i then (P ω).word (U ω) v c side else 1))
      (cost Q b n a) := by
  have hp : Net Q (source Ω (pair d₀ v.toEmbedding))
      {SlotLogic.phase ctrl U P v c side} (budget Q n a) :=
    h.phase (x:=fun z : Ω × I × Fin D => z.2.2) (p:=fun z : Ω × I × Fin D => ctrl z.2.1)
      (constants _ d₀ v) (input _ d₀ v) ht c side
  have hh := QueryPermutation.signed (move_involutive ctrl U v c) (h.output ht c) hp
  simp only [selected] at hh
  exact QueryPermutation.system hh

end Qatlib.Papers.LindbladSim16.MainResults.SlotLogic
