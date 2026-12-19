/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.Cnot.WordExecution
public import Qatlib.Concepts.Execution.Cost.CostModels.CountBridge
public import Qatlib.Concepts.Execution.Cost.Reflection.Counts

@[expose] public section

/-!
# Costs of controlled-NOT programs

Explicit matrix steps, elementary instructions and decomposed blocks have separate
units. No optimal T count, scheduling depth or width is inferred from a list.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CostModels.Reflection
open Qatlib.Concepts.CostModels.Profile
open Qatlib.Concepts.CostModels.CountBridge

namespace Qatlib.Concepts.CircuitLang.Gates.Cnot

variable {n : ℕ}

/-- The measured elementary counts of a word, retaining the explicit matrix step unit. -/
noncomputable def profile (w : Word n) : CostProfile :=
  { wordProfile (program w) with
    oneQ := some (count single (gates w))
    twoQ := some (count pair (gates w))
    tCount := some (count phase (gates w)) }

/-- Every pair contributes exactly one two-qubit instruction and no other elementary gate. -/
theorem elementary (w : Word n) :
    count single (gates w) = 0 ∧ count pair (gates w) = w.length ∧ count phase (gates w) = 0 := by
  induction w with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p w ih =>
    simp only [gates, count, List.map_cons, List.sum_cons, single, pair, phase, List.length_cons] at *
    exact ⟨(zero_add _).trans ih.1, by rw [ih.2.1, add_comm], (zero_add _).trans ih.2.2⟩

/-- Sequential counts add, preserving the absence of depth and width estimates. -/
theorem profile_append (u v : Word n) : profile (u ++ v) = serial (profile u) (profile v) := by
  have p : program (u ++ v) = program u ++ program v := by
    simp [program, gates, reflectionCompile]
  have g : gates (u ++ v) = gates u ++ gates v := List.map_append
  ext <;> simp [profile, p, g, profAppend, serial, optAdd, count_append]

/-- Reading the number of blocks requires a decomposition of the given word. -/
def Decomposition (w : Word n) (blocks : List (Word n)) : Prop :=
  blocks.flatten = w ∧ ∀ b ∈ blocks, b ≠ []

/-- The block count can be smaller than the explicit matrix count, but cannot exceed it. -/
theorem blocks_le_steps (w : Word n) (blocks : List (Word n)) (h : Decomposition w blocks) :
    blocks.length ≤ GateCount (program w) := by
  rw [program, gateCount_reflectionCompile, gates, List.length_map, ← h.1]
  have hn := h.2
  clear h
  induction blocks with
  | nil => exact le_rfl
  | cons b bs ih =>
    have hb := List.length_pos_iff.mpr (hn b List.mem_cons_self)
    have ht := ih (fun c hc => hn c (List.mem_cons_of_mem _ hc))
    rw [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- A single legal word supplies its basis action and its measured resource profile. -/
theorem run_with_cost (w : Word n) (hw : Legal w) (x : Reg n) :
    Run 1 (program w) (Ket x) = Ket (act w x) ∧
    profile w = {
      queries := some 0
      macroGates := some w.length
      oneQ := some 0
      twoQ := some w.length
      tCount := some 0
      depth := none
      width := none } := by
  obtain ⟨h₁, h₂, ht⟩ := elementary w
  refine ⟨run_basis w hw x, ?_⟩
  simp only [profile, wordProfile, h₁, h₂, ht, program, queryCount_reflectionCompile,
    gateCount_reflectionCompile]
  simp [gates]

end Qatlib.Concepts.CircuitLang.Gates.Cnot
