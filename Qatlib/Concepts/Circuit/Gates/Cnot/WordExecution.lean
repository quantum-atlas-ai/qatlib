/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.FiniteGateDescription

@[expose] public section

/-!
# CNOT words on Boolean registers

Control and target are ordered. The first list entry acts first and hence appears on
the right of a product of matrices. Matrix equalities below use every basis column.
Only the checked interpreter rejects invalid addresses.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription

namespace Qatlib.Concepts.CircuitLang.Gates.Cnot

variable {n : ℕ}

/-- An ordered control and target pair for each gate, in execution order. -/
abbrev Word (n : ℕ) := List (Fin n × Fin n)

/-- Distinct wires are required at every step, including gates later cancelled. -/
def Legal (w : Word n) : Prop := ∀ p ∈ w, p.1 ≠ p.2

/-- Read the control from the current state before each target update. -/
def act (w : Word n) (x : Reg n) : Reg n :=
  w.foldl (fun y p => Function.update y p.2 (y p.2 ^^ y p.1)) x

/-- Encode the two wire addresses without reducing out-of-range natural numbers modulo n. -/
def codes (w : Word n) : List FiniteGateCode :=
  w.map fun p => .cx p.1.val p.2.val

/-- Embed a CNOT word into the local elementary gate vocabulary. -/
def gates (w : Word n) : List (ReflectionGate n) := w.map Sum.inr

/-- Compile a word as explicit matrix steps. This operation does not check legality. -/
noncomputable def program (w : Word n) : Circuit (Reg n) :=
  reflectionCompile (gates w)

/-- The natural-number address check agrees with distinctness of finite wires. -/
theorem codes_legal (w : Word n) : finiteWordLegal n (codes w) = true ↔ Legal w := by
  simp only [finiteWordLegal, codes, List.all_eq_true, List.forall_mem_map,
    finiteCodeLegal, decide_eq_true_eq]
  exact ⟨fun h p hp e => (h p hp).2.2 (congrArg Fin.val e),
    fun h p hp => ⟨p.1.isLt, p.2.isLt, fun e => h p hp (Fin.ext e)⟩⟩

/-- Checked addresses and elementary steps compile to exactly the same circuit. -/
theorem codes_compile (w : Word n) (hw : Legal w) :
    finiteCodeCircuit n (codes w) = program w := by
  simp only [finiteCodeCircuit, codes, program, gates, reflectionCompile, List.map_map]
  apply List.map_congr_left
  intro p hp
  have h : p.1.val < n ∧ p.2.val < n ∧ p.1.val ≠ p.2.val :=
    ⟨p.1.isLt, p.2.isLt, fun e => hw p hp (Fin.ext e)⟩
  simp [Function.comp, finiteCodeMatrix, h, reflectionGateMatrix]

/-- The compiled circuit acts by the left fold of XOR updates on each basis label. -/
theorem run_basis (w : Word n) (hw : Legal w) (x : Reg n) :
    Run 1 (program w) (Ket x) = Ket (act w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    have hp := hw p List.mem_cons_self
    have ht : Legal w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    change Run 1 (Step.gate (cnotGate n p.1 p.2) :: program w) (Ket x) = _
    rw [run_gate, applyGate_cnotGate_ket _ _ _ hp, ih ht]
    rfl

/-- The checked interpreter accepts a valid word and returns exactly its basis action. -/
theorem checked_basis (w : Word n) (hw : Legal w) (x : Reg n) :
    finiteWordRun n (codes w) (Ket x) = some (Ket (act w x)) := by
  rw [finiteWordRun, ite_eq_left ((codes_legal w).mpr hw), codes_compile w hw, run_basis w hw]

/-- A bad address or a coincident pair rejects the whole word for any input state. -/
theorem reject (a b : ℕ) (h : n ≤ a ∨ n ≤ b ∨ a = b)
    (u v : List FiniteGateCode) (x : QState (Reg n)) :
    finiteWordRun n (u ++ .cx a b :: v) x = none := by
  have bad : finiteCodeLegal n (.cx a b) = false := by
    simp only [finiteCodeLegal, decide_eq_false_iff_not]
    omega
  simp [finiteWordRun, finiteWordLegal, bad]

/-- Sequential execution puts the second matrix to the left of the first. -/
theorem denote_concat (u v : Word n) :
    Denote 1 (program (u ++ v)) = Denote 1 (program v) * Denote 1 (program u) := by
  simp only [program, gates, reflectionCompile, List.map_append, denote_append]

/-- Equality of all basis outputs implies equality on arbitrary states by column extensionality. -/
theorem denote_eq_of_fold_eq (u v : Word n) (hu : Legal u) (hv : Legal v)
    (h : ∀ x, act u x = act v x) :
    Denote 1 (program u) = Denote 1 (program v) := by
  ext i j
  rw [← applyGate_eq_mulVec_ket (Denote 1 (program u)) j i,
    ← applyGate_eq_mulVec_ket (Denote 1 (program v)) j i,
    ← run_denote, ← run_denote, run_basis u hu, run_basis v hv, h]

/-- Reversing the word inverts its basis action, even when targets repeat. -/
theorem fold_reverse (w : Word n) (hw : Legal w) (x : Reg n) :
    act w.reverse (act w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    have ht : Legal w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    have hp := hw p List.mem_cons_self
    rw [List.reverse_cons]
    simp only [act, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih ht]
    exact cnotUpdate_involutive n p.1 p.2 hp x

/-- The reversed execution is a left inverse on the entire complex state space. -/
theorem denote_reverse (w : Word n) (hw : Legal w) :
    Denote 1 (program w.reverse) * Denote 1 (program w) = 1 := by
  have hr : Legal w.reverse := fun p hp => hw p (List.mem_reverse.mp hp)
  have h : Legal (w ++ w.reverse) := by
    intro p hp
    exact (List.mem_append.mp hp).elim (hw p) (hr p)
  rw [← denote_concat]
  have e := denote_eq_of_fold_eq (w ++ w.reverse) [] h (by simp [Legal]) (fun x => by
    simpa only [act, List.foldl_append, List.foldl_nil] using fold_reverse w hw x)
  exact e

/-- Relabel wires by a permutation. The new register reads the old register at the preimage. -/
theorem fold_relabel (e : Equiv.Perm (Fin n)) (w : Word n) (x : Reg n) :
    act (w.map fun p => (e p.1, e p.2)) (x ∘ e.symm) = act w x ∘ e.symm := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    have he : Function.update (x ∘ e.symm) (e p.2) (x p.2 ^^ x p.1) =
        Function.update x p.2 (x p.2 ^^ x p.1) ∘ e.symm := by
      funext i
      obtain ⟨j, rfl⟩ := e.surjective i
      by_cases hj : j = p.2 <;> simp [Function.update, hj]
    simp only [act, List.map_cons, List.foldl_cons, Function.comp_apply, Equiv.symm_apply_apply]
    rw [he]
    exact ih _

end Qatlib.Concepts.CircuitLang.Gates.Cnot
