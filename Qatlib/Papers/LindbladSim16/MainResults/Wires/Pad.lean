/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Compile

@[expose] public section

/-!
# Original record, two constants and an explicit clean scratch region
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Wires

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native

variable {I J K : Type} {a b c g h k n s t : ℕ}

/-- All input bits in a given physical code. -/
def bits (e : I → Reg b) : Signals I := Set.range (fun i => fun x => e x i)

/-- Constants plus the directly accessible record bits. -/
def source (e : I ↪ Reg b) : Signals I :=
  bits e ∪ Set.range (fun b : Bool => fun _ : I => b)

/-- Extend the original record by two fixed bits before the data and
a specified number of free wires after the data. -/
def pad (e : I ↪ Reg b) (k : ℕ) : I ↪ Reg (2+b+k) :=
  (e.trans (suffix b ![false,true])).trans (prefixBits (2+b) (fun _ => false))

theorem pad_code [Fintype I] {e : I ↪ Reg b} {U : Matrix I I ℂ} (hc : Compiles e U g) (k : ℕ) :
    Compiles (pad e k) U g :=
  place (place hc (suffix_place _ _)) (prefix_place _ _)

theorem pad_clean (e : I ↪ Reg b) (k : ℕ) : Clean (pad e k) (2+b) := by
  intro i hi x
  let j : Fin k := ⟨i.val-(2+b),by omega⟩
  have he : i = Fin.natAdd (2+b) j := Fin.ext (by simp [j]; omega)
  rw [he]
  exact suffix_read _ (fun _ : Fin k => false) _

theorem pad_shows (e : I ↪ Reg b) (k : ℕ) : Shows (pad e k) (2+b) (source e) := by
  have he (i : Fin (2+b)) (x : I) :
      pad e k x (i.castAdd k) = suffix b ![false,true] (e x) i :=
    prefix_read _ _ _
  rintro p (⟨i,rfl⟩ | ⟨a,rfl⟩)
  · let j := Fin.natAdd 2 i
    exact ⟨j.castAdd k,j.isLt,fun x => (he j x).trans (suffix_read ![false,true] (e x) i)⟩
  · let i : Fin 2 := if a then 1 else 0
    let j := i.castAdd b
    refine ⟨j.castAdd k,j.isLt,fun x => (he j x).trans ?_⟩
    have hh := prefix_read ![false,true] (e x) i
    exact hh.trans (by cases a <;> rfl)

/-- A shared derivation produces an extended code on which every
computed bit can be read by a single wire address. -/
theorem Net.execute {e : I ↪ Reg b} {A : Signals I} (hn : Net (source e) A k) :
    ∃ f, Moves (pad e k) f (cellPrice*k) ∧ Shows f (2+b+k) A := by
  obtain ⟨f,hf,_,_,hs⟩ := hn.compile (by omega) le_rfl (pad_clean e k) (pad_shows e k)
  exact ⟨f,hf,hs⟩

end Qatlib.Papers.LindbladSim16.MainResults.Wires
