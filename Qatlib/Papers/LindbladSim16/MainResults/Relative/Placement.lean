/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Adjoint
public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Route

@[expose] public section

/-!
# Using the same relative program under any wire embedding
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

def place (w : Fin n ↪ Fin N) : Instr Q n → Instr Q N
  | .inl a => .inl (Native.route w a)
  | .inr p => .inr (p.route w)

variable {w : Fin n ↪ Fin N} {f : Reg n ↪ Reg N}

theorem place_valid {a : Instr Q n} (ha : valid a) : valid (place w a) := by
  cases a with
  | inl g => exact Native.route_legal w ha
  | inr _ => trivial

theorem place_legal {l : Plan Q n} (hl : Legal l) : Legal (l.map (place w)) := by
  intro a ha
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  exact place_valid (hl _ hg)

theorem place_action (ω : Ω) (hp : Placement w f) {a : Instr Q n} (ha : valid a) :
    action ω (place w a) * pack f = pack f * action ω a := by
  cases a with
  | inl g => exact hp.gate ha
  | inr p => exact p.place ω hp

theorem place_run (ω : Ω) (hp : Placement w f) {l : Plan Q n} (hl : Legal l) :
    run ω (l.map (place w)) * pack f = pack f * run ω l := by
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    rw [List.map_cons,run,run,Matrix.mul_assoc,place_action ω hp (hl _ List.mem_cons_self),
      ←Matrix.mul_assoc,ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)),Matrix.mul_assoc]

end Qatlib.Papers.LindbladSim16.MainResults.Relative
