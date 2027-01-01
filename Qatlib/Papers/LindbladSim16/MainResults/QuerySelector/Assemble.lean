/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QuerySelector.Conditioned
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Words

@[expose] public section

/-!
# Multiplexed selection by a common family of conditional gates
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

open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Iterate over the finite label set. Exactly one condition is
true on each input. All costs are charged also on inactive branches. -/
theorem collect (y : I → J) (F : Ω → J → Operator D)
    (hc : ∀ j, Conditioned Q v d₀ (fun i => decide (y i = j)) a (fun ω => F ω j) g) :
    Compiled Q (fun _ => pair (layout Q d₀ n a) v.toEmbedding)
      (fun ω => select (fun i => F ω (y i))) (Fintype.card J*g) := by
  suffices hh : ∀ s : Finset J, Compiled Q (fun _ => pair (layout Q d₀ n a) v.toEmbedding)
      (fun ω => select (fun i => if y i ∈ s then F ω (y i) else 1)) (s.card*g) by
    simpa using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_mul]
    refine (Compiled.idle Q (fun _ => pair (layout Q d₀ n a) v.toEmbedding)).congr ?_
    intro ω
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases he : i=j <;> simp [select,Matrix.one_apply,he]
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
    refine (ih.mul (hc j)).congr ?_
    intro ω
    rw [select_mul]
    apply congrArg select
    funext i
    by_cases he : y i = j
    · simp [he,hj]
    · simp [he]

omit [Fintype J] [DecidableEq J] in
/-- Selection in chronological order on a retained record. -/
theorem word_program (e : I ↪ Reg b) (v : Fin D ≃ Reg n)
    (y : I → Fin h → J) (F : Ω → J → Operator D)
    (hc : ∀ j, Compiled Q (fun _ => pair e v.toEmbedding)
      (fun ω => select (fun i => F ω (y i j))) g) :
    Compiled Q (fun _ => pair e v.toEmbedding)
      (fun ω => select (fun i => word (F ω) (y i))) (h*g) := by
  induction h with
  | zero =>
    rw [zero_mul]
    refine (Compiled.idle Q (fun _ => pair e v.toEmbedding)).congr ?_
    intro ω
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases he : i=j <;> simp [word,select,Matrix.one_apply,he]
  | succ h ih =>
    rw [Nat.succ_mul]
    have hh := ih (fun i j => y i j.succ) (fun j => hc j.succ)
    refine (hh.mul (hc 0)).congr ?_
    intro ω
    rw [select_mul]
    rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem record_read (e : I ↪ Reg b) (d : J ↪ Reg c) (y : I → Fin h → J) (i : Fin h) :
    Proposal.Reads (Wires.record e (fun x => Native.many d h (y x))) d (fun x => y x i) := by
  have hr : Proposal.Reads (Wires.record e (fun x => Native.many d h (y x)))
      (Native.many d h) y :=
    ⟨⟨Fin.natAdd b,Fin.natAdd_injective _ _⟩,fun x j => Native.suffix_read _ _ j⟩
  exact hr.trans (Proposal.Reads.at_index d i)

end Qatlib.Papers.LindbladSim16.MainResults.QuerySelector
