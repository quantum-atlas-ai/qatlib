/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ControlAction
import Mathlib.Tactic.Ring

/-!
# Multi-control reduction with fresh flags

Appendix V A of [GluzaEtAl2024ImagDBrak], Eqs. (209)–(210), uses
temporary logical ANDs followed by one full Toffoli. We give a serial
reduction of the controls with one new clean wire for every intermediate
AND. The T count depends on the number of internal ANDs. No claim is
made about matching the depth of a balanced reduction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.FreshControls

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction

variable {N : ℕ}

/-- Each pair gives one further input and a fresh flag for the preceding controls. -/
abbrev Tail (N : ℕ) := List (Fin N × Fin N)

/-- Data controls, in the order in which the reduction consumes them. -/
def inputs (a b : Fin N) (cs : Tail N) : List (Fin N) := a :: b :: cs.map Prod.fst

/-- All remaining control and flag addresses, in pairs. -/
def addresses (cs : Tail N) : List (Fin N) := cs.flatMap fun p => [p.1, p.2]

/-- Every wire appears in exactly one role. -/
def Distinct (a b t : Fin N) (cs : Tail N) : Prop :=
  (a :: b :: t :: addresses cs).Nodup

/-- Clean flag condition on a basis vector, with no restriction on the input controls. -/
def Clean (cs : Tail N) (x : Reg N) : Prop := ∀ z ∈ cs, x z.2 = false

/-- Compute each temporary flag and erase it in the reverse order.
The new input of a pair is consumed in the next subprogram. -/
def chain (q : Job) (bits : ℕ → Bool) (t : Fin N) :
    Fin N → Fin N → Tail N → Trace N
  | a, b, [] => terminal a b t q
  | a, b, (c,u) :: cs =>
    relative a b u ++ chain q bits t u c cs ++ erase a b u (bits cs.length)

/-- Number of triggered CZ corrections on the temporary flags. -/
def corrections (bits : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => corrections bits k + if bits k then 1 else 0

private theorem distinct_tail {a b c u t : Fin N} {cs : Tail N}
    (hd : Distinct a b t ((c,u) :: cs)) :
    a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ a ≠ t ∧ b ≠ t ∧ u ≠ t ∧ u ≠ c ∧
      u ∉ addresses cs ∧ Distinct u c t cs := by
  simp only [Distinct, addresses, List.flatMap_cons, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, not_or] at hd ⊢
  grind

private theorem unused {i : Fin N} {cs : Tail N} (h : i ∉ addresses cs) :
    i ∉ cs.map Prod.fst ∧ i ∉ cs.map Prod.snd := by
  constructor <;> intro he <;> apply h <;> obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he <;>
    exact List.mem_flatMap.mpr ⟨z,hz,by simp⟩

/-- The data-control predicate is independent of the output wire. -/
theorem independent {a b t : Fin N} {cs : Tail N} (hd : Distinct a b t cs) :
    Independent (fun x => (inputs a b cs).all x) t := by
  simp only [Distinct, List.nodup_cons, List.mem_cons, not_or] at hd
  intro x y
  apply all_update
  simp [inputs,Ne.symm hd.1.2.1,Ne.symm hd.2.1.1,(unused hd.2.2.1).1]

/-- With `n` controls there are `n−2` fresh intermediate flags. The last
gate contributes seven T gates and every intermediate contributes four. -/
theorem chain_cost {a b t : Fin N} {cs : Tail N} (hd : Distinct a b t cs)
    (q : Job) (bits : ℕ → Bool) :
    Costs (chain q bits t a b cs) (4*cs.length+7)
      (3*cs.length + 6 + feedbackCount q + corrections bits cs.length)
      (cs.length + extra q) (extra q) := by
  induction cs generalizing a b with
  | nil =>
    simp only [Distinct,addresses,List.flatMap_nil,List.nodup_cons,List.mem_cons,
      not_or] at hd
    simpa only [chain,List.length_nil,mul_zero,zero_add,corrections,add_zero] using
      terminal_cost hd.1.1 hd.1.2.1 hd.2.1.1 q
  | cons z cs ih =>
    obtain ⟨c,u⟩ := z
    obtain ⟨hab,ha,hb,_,_,_,_,_,ht⟩ := distinct_tail hd
    have h := ((relative_cost ha hb).append (ih ht)).append
      (erase_cost hab u (bits cs.length))
    simp only [chain,List.length_cons,corrections]
    convert h using 1 <;> omega

/-- Every measurement branch implements the requested action, with every
temporary flag restored and a common real amplitude. -/
theorem chain_basis {a b t : Fin N} {cs : Tail N} (hd : Distinct a b t cs)
    (q : Job) (bits : ℕ → Bool) (x : Reg N) (hx : Clean cs x) (hr : Ready q (x t)) :
    Acts (chain q bits t a b cs) q t (cs.length + extra q) x ((inputs a b cs).all x) := by
  induction cs generalizing a b x with
  | nil =>
    simp only [Distinct,addresses,List.flatMap_nil,List.nodup_cons,List.mem_cons,not_or] at hd
    simp only [chain,inputs,List.map_nil,List.all_cons,List.all_nil,Bool.and_true,
      List.length_nil,zero_add]
    exact terminal_basis hd.1.1 hd.1.2.1 hd.2.1.1 q x hr
  | cons z cs ih =>
    obtain ⟨c,u⟩ := z
    obtain ⟨hab,ha,hb,hat,hbt,hut,huc,hu,ht⟩ := distinct_tail hd
    let y := Function.update x u (x a && x b)
    have hh : Clean cs y := by
      intro z hz
      have hzu : z.2 ≠ u := fun he => (unused hu).2 (List.mem_map.mpr ⟨z,hz,he⟩)
      exact (Function.update_of_ne hzu _ _).trans (hx z (List.mem_cons_of_mem _ hz))
    have hy : y t = x t := Function.update_of_ne hut.symm _ _
    have h := ih ht y hh (by rw [hy]; exact hr)
    have he : (inputs u c cs).all y = (inputs a b ((c,u) :: cs)).all x := by
      simp only [inputs, List.map_cons, List.all_cons, y, Function.update_self,
        Function.update_of_ne huc.symm, all_update (unused hu).1, Bool.and_assoc]
    rw [he] at h
    rw [chain, List.length_cons, Nat.add_right_comm]
    exact h.withFlag _ (hx _ List.mem_cons_self) hab ha hb hat hbt hut

end Qatlib.Papers.ImagDBrak24.MainResults.FreshControls
