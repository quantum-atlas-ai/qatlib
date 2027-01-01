/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Oracle

@[expose] public section

/-!
# One list of ordinary gates and reversible XOR queries for all instances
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

/-- Either one ordinary single-qubit gate or CNOT, or one call to
the named device at fixed wire addresses. -/
abbrev Instr (Q : Device Ω) (n : ℕ) := ReflectionGate n ⊕ Call Q n

abbrev Plan (Q : Device Ω) (n : ℕ) := List (Instr Q n)

def valid : Instr Q n → Prop
  | .inl a => reflectionGateLegal a
  | .inr _ => True

def Legal (l : Plan Q n) := ∀ a ∈ l, valid a

def action (ω : Ω) : Instr Q n → Matrix (Reg n) (Reg n) ℂ
  | .inl a => reflectionGateMatrix a
  | .inr p => permMatrix (p.act ω)

/-- Chronological semantics. Only the query action mentions ω. -/
def run (ω : Ω) : Plan Q n → Matrix (Reg n) (Reg n) ℂ
  | [] => 1
  | a :: l => run ω l * action ω a

theorem append (ω : Ω) (l u : Plan Q n) : run ω (l++u) = run ω u * run ω l := by
  induction l with
  | nil => simp [run]
  | cons a l ih => rw [List.cons_append,run,ih,run,Matrix.mul_assoc]

theorem legal_append {l u : Plan Q n} : Legal (l++u) ↔ Legal l ∧ Legal u := by
  simp only [Legal,List.mem_append,or_imp,forall_and]

theorem unitary (ω : Ω) {l : Plan Q n} (hl : Legal l) :
    run ω l ∈ Matrix.unitaryGroup _ ℂ := by
  induction l with
  | nil => exact one_mem _
  | cons a l ih =>
    have h := hl _ List.mem_cons_self
    refine mul_mem (ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))) ?_
    cases a with
    | inl u => exact reflectionGateMatrix_mem_unitary h
    | inr p => exact p.unitary ω

/-- Embed an ordinary compiled list without changing the gate count. -/
def native (Q : Device Ω) (l : List (ReflectionGate n)) : Plan Q n := l.map Sum.inl

theorem native_legal {l : List (ReflectionGate n)} (hl : reflectionLegal l) :
    Legal (native Q l) := by
  intro a ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  exact hl u hu

theorem native_run (ω : Ω) (l : List (ReflectionGate n)) :
    run ω (native Q l) = reflectionProgramMatrix l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (· * reflectionGateMatrix a) ih

end Qatlib.Papers.LindbladSim16.MainResults.Relative
