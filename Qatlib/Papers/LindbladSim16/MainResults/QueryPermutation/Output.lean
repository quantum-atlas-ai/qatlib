/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation.Record

@[expose] public section

/-!
# Uncomputing the work register after a coherent output
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation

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

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (prefixBits suffix prefix_read suffix_read prefix_place suffix_place)

/-- A correlated spectator is untouched by the common program.
The routed gate list is independent of the spectator value. -/
theorem hold (h : Moves Q e f g) (z : Ω × I → Reg c) :
    Moves Q (record e z) (record f z) g := by
  obtain ⟨l,hl,hg,ha⟩ := h
  let w : Fin n ↪ Fin (n+c) := Fin.castAddEmb c
  refine ⟨l.map (Relative.place w),Relative.place_legal hl,by simpa using hg,fun ω => ?_⟩
  ext y x
  let P := prefixBits n (z (ω,x))
  have hp : Placement w P := prefix_place _ _
  have hx : Relative.run ω (l.map (Relative.place w)) * pack ((e ω).trans P) =
      pack ((f ω).trans P) := by
    rw [←Native.pack_trans,←Matrix.mul_assoc,Relative.place_run _ hp hl,
      Matrix.mul_assoc,ha,Native.pack_trans]
  have hy := congrArg (fun M : Matrix (Reg (n+c)) I ℂ => M y x) hx
  rw [Native.packed_column] at hy ⊢
  exact hy

/-- The program remains unchanged when we take a family of columns. -/
theorem reinput (h : Moves Q e f g) (j : Ω → J ↪ I) :
    Moves Q (fun ω => (j ω).trans (e ω)) (fun ω => (j ω).trans (f ω)) g := by
  obtain ⟨l,hl,hg,ha⟩ := h
  refine ⟨l,hl,hg,fun ω => ?_⟩
  ext y x
  have hy := congrArg (fun M : Matrix (Reg n) I ℂ => M y (j ω x)) (ha ω)
  rw [Native.packed_column] at hy ⊢
  exact hy

/-- Running the network, copying the output and undoing the network
returns all workspace bits to their initial state. -/
theorem emit {d : I ↪ Reg n} {z : Ω × I → Reg c}
    (h : Net Q (source Ω d) (bits z) k) :
    Moves Q (record (fun _ => Wires.pad d k) (fun _ _ => false))
      (record (fun _ => Wires.pad d k) z) (2*(cellPrice*k)+c) := by
  obtain ⟨f,hf,hs⟩ := h.execute
  have he := ((hold hf (fun _ _ => false)).trans (record_all Q hs)).trans (hold hf.symm z)
  exact he.mono (by omega)

end Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation
