/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryLogic.Copy

@[expose] public section

/-!
# One coherent lookup inside a shared Boolean circuit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QueryLogic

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

/-- All returned bits, all copied address bits and a charge for
the actual oracle call. -/
def price (Q : Device Ω) := Q.width + Q.size + 1

def reply (Q : Device Ω) (l : Q.Kind) (x : Ω × I → Reg Q.width) (u : Ω × I) :=
  Q.reply u.1 l (x u)

private theorem cost (Q : Device Ω) :
    cellPrice*Q.width+1 ≤ cellPrice*price Q := by
  have hc : 1 ≤ cellPrice := by decide
  rw [price,mul_add,mul_one,mul_add]
  omega

/-- Copy the visible address, make exactly one complete reversible
query and expose the reply. Every output and scratch bit is charged. -/
theorem lookup (Q : Device Ω) (l : Q.Kind) (x : Ω × I → Reg Q.width) :
    Net Q (bits x) (bits (reply Q l x)) (price Q) := by
  intro n a e ha hn he hs
  have h₁ : a+Q.width ≤ n := by unfold price at hn; omega
  have h₂ : a+Q.width+Q.size ≤ n := by unfold price at hn; omega
  let p : Call Q n := ⟨l,block h₁,block h₂,fun i j h => by
    have hi := congrArg Fin.val h
    rw [block_index,block_index] at hi
    omega⟩
  obtain ⟨f,hf,hk,hc,hx⟩ := copy Q ha h₁ he hs
  let z := fun ω => (f ω).trans (p.undo ω).toPerm.toEmbedding
  have hz : Moves Q f z 1 := Moves.query p f
  refine ⟨z,(hf.trans hz).mono (cost Q),?_,?_,?_⟩
  · intro i hi ω u
    have ho : ¬∃ j, p.target j = i := by
      rintro ⟨j,rfl⟩
      change (block h₂ j).val < a at hi
      rw [block_index] at hi
      omega
    exact (p.away ω (f ω u) ho).trans (hk i hi ω u)
  · intro ω i hi u
    unfold price at hi
    have ho : ¬∃ j, p.target j = i := by
      rintro ⟨j,rfl⟩
      change _ ≤ (block h₂ j).val at hi
      rw [block_index] at hi
      omega
    exact (p.away ω (f ω u) ho).trans (hc ω i (by omega) u)
  · rintro _ ⟨j,rfl⟩
    refine ⟨p.target j,?_,fun ω u => ?_⟩
    · change (block h₂ j).val < a+price Q
      rw [block_index,price]
      omega
    · change p.act ω (f ω u) (p.target j) = Q.reply ω l (x (ω,u)) j
      have ht : a+Q.width ≤ (p.target j).val := Nat.le_add_right _ _
      have hd : (fun i => f ω u (p.line i)) = x (ω,u) := funext (hx ω u)
      rw [Call.output,hc ω _ ht,hd,Bool.false_xor]

end Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
