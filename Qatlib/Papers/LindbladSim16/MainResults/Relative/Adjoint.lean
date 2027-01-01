/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Program

@[expose] public section

/-!
# Separate query counts and exact inversion of relative programs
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

/-- Number of XOR calls. -/
def calls : Plan Q n → ℕ
  | [] => 0
  | .inl _ :: l => calls l
  | .inr _ :: l => calls l + 1

/-- Number of ordinary gates, including every fixed wiring operation. -/
def gates : Plan Q n → ℕ
  | [] => 0
  | .inl _ :: l => gates l + 1
  | .inr _ :: l => gates l

theorem account (l : Plan Q n) : gates l + calls l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp only [gates,calls,List.length_cons] <;> omega

def inverse : Instr Q n → Instr Q n
  | .inl a => .inl (reflectionGateAdjoint a)
  | .inr p => .inr p

theorem valid_inverse {a : Instr Q n} (h : valid a) : valid (inverse a) := by
  cases a with
  | inl g => exact reflectionGateAdjoint_legal _ h
  | inr _ => trivial

theorem inverse_action (ω : Ω) {a : Instr Q n} (h : valid a) :
    action ω (inverse a) = (action ω a)ᴴ := by
  cases a with
  | inl g => exact reflectionGateAdjoint_matrix _ h
  | inr p => exact (permMatrix_conjTranspose (p.undo ω)).symm

/-- The reversed circuit uses the same unknown oracle. -/
def adjoint (l : Plan Q n) := l.reverse.map inverse

theorem legal_adjoint {l : Plan Q n} (hl : Legal l) : Legal (adjoint l) := by
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact valid_inverse (hl v (List.mem_reverse.mp hv))

theorem adjoint_run (ω : Ω) {l : Plan Q n} (hl : Legal l) :
    run ω (adjoint l) = (run ω l)ᴴ := by
  induction l with
  | nil => simp [adjoint,run]
  | cons a l ih =>
    have h : adjoint (a::l) = adjoint l ++ [inverse a] := by simp [adjoint]
    rw [h,append,ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)),
      run,run,Matrix.one_mul,inverse_action ω (hl _ List.mem_cons_self),
      run,Matrix.conjTranspose_mul]

end Qatlib.Papers.LindbladSim16.MainResults.Relative
