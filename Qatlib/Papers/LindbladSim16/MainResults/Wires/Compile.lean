/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Write

@[expose] public section

/-!
# A clean-register compiler for shared Boolean operations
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

variable {e f : I ↪ Reg n} {A B : Signals I}

/-- The first a wires are spectators of the extension. -/
def Retains (e f : I ↪ Reg n) (a : ℕ) :=
  ∀ (i : Fin n), i.val < a → ∀ x, f x i = e x i

/-- Every required logical bit is on some allocated wire. -/
def Shows (e : I ↪ Reg n) (a : ℕ) (A : Signals I) :=
  ∀ p ∈ A, Visible e a p

theorem Visible.mono {p : I → Bool} (h : Visible e a p) (ha : a ≤ b) : Visible e b p := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi.trans_le ha,h⟩

theorem Visible.retain {p : I → Bool} (h : Visible e a p)
    (hf : Retains e f a) : Visible f a p := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi,fun x => (hf i hi x).trans (h x)⟩

theorem Clean.mono (h : Clean e a) (ha : a ≤ b) : Clean e b :=
  fun i hi => h i (ha.trans hi)

/-- The Boolean cost translates into a linear number of ordinary gates
and at most one clean bit per binary operation. All input bits survive. -/
theorem Net.compile (h : Net A B k) (ha : 2 ≤ a) (hn : a+k ≤ n)
    (he : Clean e a) (hs : Shows e a A) :
    ∃ f, Moves e f (cellPrice*k) ∧ Retains e f a ∧ Clean f (a+k) ∧ Shows f (a+k) B := by
  induction h generalizing a e with
  | subset h =>
    rw [mul_zero,add_zero]
    exact ⟨e,Moves.self _,fun _ _ _ => rfl,he,fun _ hx => hs _ (h hx)⟩
  | @cell A p q hp hq F =>
    let t : Fin n := ⟨a,hn⟩
    let f := write e t (he _ le_rfl) (fun x => F (p x) (q x))
    rw [mul_one]
    refine ⟨f,move_bit ha hn he (hs _ hp) (hs _ hq) F,?_,?_,?_⟩
    · intro i hi x
      exact Function.update_of_ne (show i ≠ t from fun h => hi.ne (congrArg Fin.val h)) _ _
    · intro i hi x
      have hne : i ≠ t := fun h => by unfold t at h; subst i; simp at hi
      exact (Function.update_of_ne hne _ _).trans (he i (by omega) x)
    · rintro _ rfl
      exact ⟨t,Nat.lt_succ_self _,fun _ => Function.update_self _ _ _⟩
  | @trans A U B s t h k ih ik =>
    obtain ⟨d,hd,hp,hc,hu⟩ := ih ha (by omega) he hs
    obtain ⟨f,hf,hq,hc',hu'⟩ := ik (by omega) (by omega) hc hu
    rw [mul_add,←add_assoc]
    exact ⟨f,hd.trans hf,fun i hi x => (hq i (by omega) x).trans (hp i hi x),hc',hu'⟩
  | frame h D ih =>
    obtain ⟨d,hd,hp,hc,hu⟩ := ih ha hn he (fun _ hi => hs _ (.inl hi))
    refine ⟨d,hd,hp,hc,?_⟩
    rintro x (hx | hx)
    · exact hu _ hx
    · exact ((hs x (.inr hx)).retain hp).mono (by omega)
  | increase h ht ih =>
    obtain ⟨d,hd,hp,hc,hu⟩ := ih ha (by omega) he hs
    exact ⟨d,hd.mono (Nat.mul_le_mul_left _ ht),hp,hc.mono (by omega),
      fun x hx => (hu x hx).mono (by omega)⟩

end Qatlib.Papers.LindbladSim16.MainResults.Wires
