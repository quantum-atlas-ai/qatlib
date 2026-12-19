/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Execution.Cost.CostModels.Profile

@[expose] public section

/-!
# Counting local instructions

Add a weight to each entry of the emitted word. Composite rotations are not
decomposed. The literal phase weight only recognizes T and its inverse.
-/

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

namespace Qatlib.Concepts.CostModels.Reflection

variable {n : ℕ}

/-- Count each instruction using one fixed unit throughout the word. -/
def count (weight : ReflectionGate n → ℕ) (gs : List (ReflectionGate n)) : ℕ :=
  (gs.map weight).sum

/-- Additivity holds for every choice of instruction weights. -/
theorem count_append (weight : ReflectionGate n → ℕ) (u v : List (ReflectionGate n)) :
    count weight (u ++ v) = count weight u + count weight v := by
  simp [count]

/-- A one-wire entry contributes one elementary one-qubit gate. -/
def single : ReflectionGate n → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- An addressed pair contributes one elementary two-qubit gate. -/
def pair : ReflectionGate n → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Count T and inverse T literally, without claiming an optimal decomposition. -/
noncomputable def phase : ReflectionGate n → ℕ
  | .inl (_, U) => if U = tGate then 1 else if U = tGateAdj then 1 else 0
  | .inr _ => 0

/-- Single-wire entries and pairs partition the word. -/
theorem count_partition (gs : List (ReflectionGate n)) :
    count single gs + count pair gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp [count, single, pair] at * <;> omega

end Qatlib.Concepts.CostModels.Reflection
