/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Compiled
public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Pad

@[expose] public section

/-!
# Instance-independent wiring for changing code labels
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

/-- All instances use the same wire number to represent the signal. -/
def Seen (e : Ω → I ↪ Reg n) (a : ℕ) (p : Ω × I → Bool) :=
  ∃ i : Fin n, i.val < a ∧ ∀ ω x, e ω x i = p (ω,x)

/-- Every wire in the allocated prefix remains unchanged. -/
def Keep (e f : Ω → I ↪ Reg n) (a : ℕ) :=
  ∀ i : Fin n, i.val < a → ∀ ω x, f ω x i = e ω x i

def Shows (e : Ω → I ↪ Reg n) (a : ℕ) (A : Signals (Ω × I)) :=
  ∀ p ∈ A, Seen e a p

def Clean (e : Ω → I ↪ Reg n) (a : ℕ) := ∀ ω, Wires.Clean (e ω) a

theorem Seen.keep (h : Seen e a p) (hf : Keep e f a) (ha : a ≤ b) : Seen f b p := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi.trans_le ha,fun ω x => (hf i hi ω x).trans (h ω x)⟩

theorem Keep.trans (h : Keep e f a) (hu : Keep f u b) (ha : a ≤ b) : Keep e u a :=
  fun i hi ω x => (hu i (hi.trans_le ha) ω x).trans (h i hi ω x)

/-- If the two inputs happen to be the same wire, reserve one of
the two spectator wires and use a truth table independent of it. -/
theorem pair_signals (ha : 2 ≤ a) (hb : a ≤ n) (hp : Seen e a p) (hq : Seen e a q)
    (F : Bool → Bool → Bool) :
    ∃ i j : Fin n, i.val < a ∧ j.val < a ∧ i ≠ j ∧
      ∃ G : Bool → Bool → Bool, ∀ ω x, F (p (ω,x)) (q (ω,x)) = G (e ω x i) (e ω x j) := by
  obtain ⟨i,hi,he⟩ := hp
  obtain ⟨j,hj,hd⟩ := hq
  by_cases h : i=j
  · subst j
    obtain ⟨l,hl,hn⟩ : ∃ l : Fin n, l.val < a ∧ i ≠ l := by
      by_cases hz : i.val = 0
      · exact ⟨⟨1,by omega⟩,by simp; omega,fun h => by simp [Fin.ext_iff,hz] at h⟩
      · exact ⟨⟨0,by omega⟩,by simp; omega,fun h => hz (congrArg Fin.val h)⟩
    exact ⟨i,l,hi,hl,hn,fun z _ => F z z,fun ω x => by rw [←he ω x,←hd ω x]⟩
  · exact ⟨i,j,hi,hj,h,F,fun ω x => by rw [he,hd]⟩

end Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
