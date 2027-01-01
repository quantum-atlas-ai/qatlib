/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.BinaryReduction
public import Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags

@[expose] public section

/-!
# Computing and reversing a tree of AND flags

Every fresh-target merge uses the same three-CNOT relative Toffoli
word. We reverse the list with a measured erasure at each target.
The root has the same role as any other occupied work bit during
this erasure. It contributes its own classical bit to the record.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.TreeFlags

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open Qatlib.Papers.RiemannQITE25.MainResults.BinaryReduction

variable {N : ℕ}

/-- The physical operations of the forward tree, in execution order. -/
def forward (js : List (Merge N)) : List (ReflectionGate N) :=
  js.flatMap (fun j => sourceRelativeToffoliSteps j.left j.right j.target)

/-- Reverse the tree one target at a time. A measurement result is
indexed by the position of its join in the forward schedule. -/
def erase : (js : List (Merge N)) → Reg js.length → Matrix (Reg N) (Reg N) ℂ
  | [], _ => 1
  | j :: js, b => recover j.left j.right j.target (b 0) * erase js (fun i => b i.succ)

/-- The CZ corrections selected by the recorded classical results, in
their actual reverse execution order. Measurement and reset act locally. -/
def corrections : (js : List (Merge N)) → Reg js.length → List (ReflectionGate N)
  | [], _ => []
  | j :: js, b => corrections js (fun i => b i.succ) ++ feedback j.left j.right (b 0)

/-- Exact number of two-qubit gates in the physical computation. -/
theorem forward_cost (js : List (Merge N)) : cnots (forward js) = 3 * js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [forward, List.flatMap_cons, cnots_append, List.length_cons]
    change 3 + cnots (forward js) = _
    omega

/-- Two complementary measurement records pay exactly once per join. -/
theorem complementary (js : List (Merge N)) (b : Reg js.length) :
    cnots (corrections js b) + cnots (corrections js fun i => !(b i)) = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [corrections, corrections, cnots_append, cnots_append, feedback_cost, feedback_cost]
    conv_rhs => rw [List.length_cons]
    have h := ih (fun i => b i.succ)
    cases b 0 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;> omega

variable {active : List (Fin N)} {js : List (Merge N)} {r : Fin N}

/-- Both the unconditional gates and every possible feedback gate use
admissible wires and unitary one-qubit operations. -/
theorem legal (h : Reduces active js r) :
    reflectionLegal (forward js) ∧ ∀ b, reflectionLegal (corrections js b) := by
  induction h with
  | done => simp [forward, corrections, reflectionLegal]
  | @step _ _ _ j js _ _ hj _ _ _ _ ih =>
    rw [forward, List.flatMap_cons, reflectionLegal_append]
    refine ⟨⟨sourceRelativeToffoliSteps_legal _ _ _ hj.2.1 hj.2.2, ih.1⟩, fun b => ?_⟩
    rw [corrections, reflectionLegal_append]
    exact ⟨ih.2 _, feedback_legal _ _ hj.1 _⟩

/-- A basis input whose targets are all clean evolves according to the
Boolean schedule. Each recorded output of its erasure restores the full
input with amplitude `1/√2` per join. -/
theorem compute_erase (h : Reduces active js r) (x : Reg N)
    (hx : ∀ j ∈ js, x j.target = false) :
    Run 1 (reflectionCompile (forward js)) (Ket x) = Ket (run js x) ∧
    ∀ b, ApplyGate (erase js b) (Ket (run js x)) =
      (Real.sqrt 2 : ℂ)⁻¹ ^ js.length • Ket x := by
  induction h generalizing x with
  | done => simp [run, forward, reflectionCompile, erase, applyGate_one]
  | @step _ _ _ j js _ _ hj _ hu _ _ ih =>
    let y := Function.update x j.target (x j.left && x j.right)
    have hy : ∀ k ∈ js, y k.target = false := by
      intro k hk
      have hn : k.target ≠ j.target :=
        fun e => hu (List.mem_map.mpr ⟨k, hk, e⟩)
      unfold y
      rw [Function.update_of_ne hn]
      exact hx k (List.mem_cons_of_mem _ hk)
    have hx0 := hx j (List.mem_cons_self ..)
    have hw : Run 1 (reflectionCompile (sourceRelativeToffoliSteps j.left j.right j.target))
        (Ket x) = Ket y := by
      rw [sourceRelativeToffoliSteps_ket _ _ _ hj.2.1 hj.2.2]
      simp only [hx0, Bool.and_false, Bool.false_eq_true, Bool.false_xor, ↓reduceIte, one_smul]
      rfl
    obtain ⟨hf,he⟩ := ih y hy
    constructor
    · rw [forward, List.flatMap_cons, reflectionCompile_append, run_append, hw]
      exact hf
    · intro b
      rw [erase, applyGate_mul, run]
      change ApplyGate _ (ApplyGate (erase js (fun i => b i.succ)) (Ket (run js y))) = _
      rw [he, reflectionApplyGate_smul, ← hw, recover_clean _ _ _ hj.1 hj.2.1 hj.2.2 _ x hx0,
        smul_smul, List.length_cons, pow_succ]

end Qatlib.Papers.RiemannQITE25.MainResults.TreeFlags
