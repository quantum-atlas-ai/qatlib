/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryLogic.Net

@[expose] public section

/-!
# Composing ordinary logic with complete XOR calls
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

namespace Net

theorem subset (Q : Device Ω) (h : B ⊆ A) : Net Q A B 0 := known Q (.subset h)

theorem left (h : Net Q A B k) (hc : A ⊆ C) : Net Q C B k := by
  simpa only [zero_add] using (subset Q hc).trans h

theorem right (h : Net Q A B k) (hc : C ⊆ B) : Net Q A C k := by
  simpa only [add_zero] using h.trans (subset Q hc)

theorem keep (h : Net Q A B k) : Net Q A (A ∪ B) k :=
  ((h.frame A).left (Set.union_subset Set.Subset.rfl Set.Subset.rfl)).right
    (Set.union_comm A B).le

theorem chain (h : Net Q A B k) (u : Net Q (A ∪ B) C s) : Net Q A C (k+s) :=
  h.keep.trans u

theorem both (h : Net Q A B k) (u : Net Q A C s) : Net Q A (B ∪ C) (k+s) :=
  (h.chain (u.frame B)).right (Set.union_comm B C).le

theorem all [Fintype J] (f : J → Signals (Ω × I)) (h : ∀ j, Net Q A (f j) s) :
    Net Q A (⋃ j, f j) (Fintype.card J*s) := by
  classical
  suffices hh : ∀ T : Finset J, Net Q A (⋃ j ∈ T, f j) (T.card*s) by
    simpa using hh Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp; exact subset Q (Set.empty_subset _)
  | @insert j T hj ih =>
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul,add_comm]
    have he : (⋃ i ∈ insert j T, f i) = f j ∪ ⋃ i ∈ T, f i := by
      ext p
      simp
    rw [he]
    exact (h j).both ih

end Net

end Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
