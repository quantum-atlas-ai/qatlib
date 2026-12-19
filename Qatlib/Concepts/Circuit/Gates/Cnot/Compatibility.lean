/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.Cnot.Cost
public import Qatlib.Concepts.Circuit.Gates.GateKit.Cor74Counts
public import Qatlib.Concepts.Search.Walks.WalkSearch.FrameSpectral.WalkAccessConstructionCircuitLemmas

@[expose] public section

/-!
# Agreement with walk access and decomposed networks

Only comparisons with existing algorithm libraries require those imports.
Elementary counts agree on all reflection words. The block field of the
network profile still counts Toffoli blocks rather than explicit matrix steps.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateKit
open Qatlib.Concepts.CircuitImpl.MultiControl (toffCount)
open Qatlib.Concepts.WalkSearch.FrameSpectral (cnotFold run_cnot_block)
open Qatlib.Concepts.CostModels.Reflection

namespace Qatlib.Concepts.CircuitLang.Gates.Cnot

variable {n : ℕ}

/-- The input and output register conventions agree definitionally with walk access. -/
theorem walk_action (w : Word n) (x : Reg n) : act w x = cnotFold w x := rfl

/-- Existing clients can keep the walk execution rule and use the new program. -/
theorem walk_program (w : Word n) (h : Legal w) (x : Reg n) :
    Run 1 (program w) (Ket x) = Ket (act w x) := by
  rw [walk_action]
  simpa only [program, gates, reflectionCompile, List.map_map, Function.comp_def,
    reflectionGateMatrix] using run_cnot_block w x h

/-- The three instruction weights reproduce the original network counts. -/
theorem network_counts (gs : List (ReflectionGate n)) :
    count single gs = oneQOf gs ∧ count pair gs = twoQOf gs ∧ count phase gs = tGateOf gs := by
  induction gs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨h₁, h₂, ht⟩ := ih
    have hs (f : ReflectionGate n → ℕ) : count f (g :: gs) = f g + count f gs := by
      simp [count]
    rw [hs, hs, hs, h₁, h₂, ht]
    cases g with
    | inl a =>
      rcases a with ⟨i, u⟩
      simp [single, pair, phase, oneQOf, twoQOf, tGateOf, gateTCount, add_comm]
    | inr p => simp [single, pair, phase, oneQOf, twoQOf, tGateOf, gateTCount, add_comm]

/-- Project a concrete decomposition onto its measured counts while retaining its block unit. -/
theorem network_profile (net : Cor74Net n) :
    (cor74Profile net).macroGates = some (toffCount net.blocks) ∧
    (cor74Profile net).oneQ = some (count single net.word) ∧
    (cor74Profile net).twoQ = some (count pair net.word) ∧
    (cor74Profile net).tCount = some (count phase net.word) := by
  obtain ⟨h₁, h₂, ht⟩ := network_counts net.word
  simp [cor74Profile, h₁, h₂, ht]

end Qatlib.Concepts.CircuitLang.Gates.Cnot
