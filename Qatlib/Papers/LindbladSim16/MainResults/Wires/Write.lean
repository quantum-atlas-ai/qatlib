/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Local
public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Net

@[expose] public section

/-!
# One binary operation on a clean target bit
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

/-- A wire prior to the free region stores the given signal. -/
def Visible (e : I ↪ Reg n) (a : ℕ) (p : I → Bool) :=
  ∃ i : Fin n, i.val < a ∧ ∀ x, e x i = p x

/-- All wires starting at the given index are clean. -/
def Clean (e : I ↪ Reg n) (a : ℕ) :=
  ∀ i : Fin n, a ≤ i.val → ∀ x, e x i = false

variable {e : I ↪ Reg n} {p q : I → Bool}

theorem pair_signals (ha : 2 ≤ a) (hb : a ≤ n)
    (hp : Visible e a p) (hq : Visible e a q) (f : Bool → Bool → Bool) :
    ∃ i j : Fin n, i.val < a ∧ j.val < a ∧ i ≠ j ∧
      ∃ F : Bool → Bool → Bool, ∀ x, f (p x) (q x) = F (e x i) (e x j) := by
  obtain ⟨i,hi,he⟩ := hp
  obtain ⟨j,hj,hd⟩ := hq
  by_cases h : i=j
  · subst j
    obtain ⟨l,hl,hn⟩ : ∃ l : Fin n, l.val < a ∧ i ≠ l := by
      by_cases hz : i.val = 0
      · exact ⟨⟨1,by omega⟩,by simp; omega,fun h => by simp [Fin.ext_iff,hz] at h⟩
      · exact ⟨⟨0,by omega⟩,by simp; omega,fun h => hz (congrArg Fin.val h)⟩
    exact ⟨i,l,hi,hl,hn,fun x _ => f x x,fun x => by rw [←he x,←hd x]⟩
  · exact ⟨i,j,hi,hj,h,f,fun x => by rw [he,hd]⟩

/-- Overwriting a fixed inactive digit preserves the old information. -/
def write (e : I ↪ Reg n) (t : Fin n) (ht : ∀ x, e x t = false) (p : I → Bool) :
    I ↪ Reg n where
  toFun x := Function.update (e x) t (p x)
  inj' := by
    intro x y h
    apply e.injective
    funext i
    by_cases hi : i=t
    · rw [hi,ht,ht]
    · simpa [Function.update_of_ne hi] using congrFun h i

theorem move_bit (ha : 2 ≤ a) (hb : a < n) (he : Clean e a)
    (hp : Visible e a p) (hq : Visible e a q) (f : Bool → Bool → Bool) :
    Moves e (write e ⟨a,hb⟩ (he _ le_rfl) (fun x => f (p x) (q x))) cellPrice := by
  obtain ⟨i,j,hi,hj,hij,F,hF⟩ := pair_signals ha hb.le hp hq f
  let t : Fin n := ⟨a,hb⟩
  obtain ⟨gs,hl,hg,hg'⟩ := three i j t hij
    (fun h => hi.ne (congrArg Fin.val h)) (fun h => hj.ne (congrArg Fin.val h)) F
  refine ⟨gs,hl,hg,?_⟩
  ext y x
  rw [packed_column,pack_apply]
  have hx := hg' (e x)
  rw [he _ le_rfl, Bool.false_xor,←hF] at hx
  have hy := congrFun hx y
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] at hy
  exact hy

end Qatlib.Papers.LindbladSim16.MainResults.Wires
