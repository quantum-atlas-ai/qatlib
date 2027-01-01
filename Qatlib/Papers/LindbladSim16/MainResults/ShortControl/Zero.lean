/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ShortControl.Clean

@[expose] public section

/-!
# Linear elementary costs of the two bare zero reflections
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ShortControl

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Wires
  (Moves source cellPrice Visible pad)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean
  (Has constants equals)

variable {I J : Type} {b c n k g D m q r h : ℕ}

/-- Ordinary one-qubit and CNOT cost for either bare reflection,
including initialization and uncomputation of all temporary bits. -/
def checkPrice (b : ℕ) := 5 + 4*cellPrice*b

theorem reflect [Fintype I] [DecidableEq I] {e : I ↪ Reg b} {p : I → Bool}
    (hp : Has (source e) p (b*2)) :
    Compiles (clean e (b*2)) (mark p) (checkPrice b) := by
  obtain ⟨f,hf,hs⟩ := Wires.Net.execute hp
  have hc := ((clean_to_pad e _).trans hf).around (hs p rfl).sign_gate
  rw [show 2*(2+cellPrice*(b*2))+1 = checkPrice b by unfold checkPrice; ring] at hc
  exact hc

theorem test [Fintype I] [DecidableEq I] (e : I ↪ Reg b) (z : I) :
    Compiles (clean e (b*2)) (mark (fun x => decide (x=z))) (checkPrice b) :=
  reflect (equals (e:=e) (x:=id) (constants e) Set.subset_union_left z)

/-- Two bare checks on exactly the same layout. The first reflection
fixes the purifier and the second tests it in addition to the indicator. -/
theorem both [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (a : I ↪ Reg b) (d : J ↪ Reg c) (z : I) (w : J) :
    let e := clean (pair a d) ((b+c)*2)
    Compiles e (mark (fun x => decide (x.1=z))) (checkPrice (b+c)) ∧
    Compiles e (mark (fun x => decide (x=(z,w)))) (checkPrice (b+c)) := by
  refine ⟨?_,test _ _⟩
  have h : Wires.bits (fun x : I × J => a x.1) ⊆ source (pair a d) := by
    rintro _ ⟨i,rfl⟩
    exact .inl ⟨i.castAdd c,funext fun x => prefix_read _ _ _⟩
  exact reflect ((equals (e:=a) (x:=Prod.fst) (constants _) h z).mono (by omega))

/-- The two zero tests used on page 20 before basis conjugation.
The parameter b counts the combined position and indicator fields,
and c counts the purifier. All physical basis states are covered. -/
theorem zero_checks (b c : ℕ) :
    let e := clean (pair (Function.Embedding.refl (Reg b))
      (Function.Embedding.refl (Reg c))) ((b+c)*2)
    let zero₁ : Reg b := fun _ => false
    let zero₂ : Reg c := fun _ => false
    Compiles e (mark (fun x => decide (x.1=zero₁))) (checkPrice (b+c)) ∧
    Compiles e (mark (fun x => decide (x=(zero₁,zero₂)))) (checkPrice (b+c)) :=
  both _ _ _ _

end Qatlib.Papers.LindbladSim16.MainResults.ShortControl
