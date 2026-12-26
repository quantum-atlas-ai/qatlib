/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-!
# Fixed matrix gates and bidirectional oracle slots

The product convention writes the first executed gate on the right. This leaf
contains only the instruction type, its matrix semantics and the two counters.
-/

namespace Qatlib.Concepts.CoherentSim.CoherentOAA

open Matrix

/-- An oracle circuit instruction consisting of a fixed matrix gate, a forward oracle query, or
an adjoint oracle query. -/
inductive AdjointStep (H : Type*) where
  | gate : Matrix H H ℂ → AdjointStep H
  | forward : AdjointStep H
  | backward : AdjointStep H

/-- The instruction transformation exchanging forward and backward oracle queries while
preserving fixed gates. -/
def swapQueries {H : Type*} : AdjointStep H → AdjointStep H
  | .gate V => .gate V
  | .forward => .backward
  | .backward => .forward

/-- The number of forward and backward oracle query instructions in a circuit word. -/
def adjointQueryCount {H : Type*} : List (AdjointStep H) → ℕ
  | [] => 0
  | .gate _ :: cs => adjointQueryCount cs
  | .forward :: cs => adjointQueryCount cs + 1
  | .backward :: cs => adjointQueryCount cs + 1

/-- The number of fixed matrix gate instructions in a circuit word. -/
def adjointGateCount {H : Type*} : List (AdjointStep H) → ℕ
  | [] => 0
  | .gate _ :: cs => adjointGateCount cs + 1
  | .forward :: cs => adjointGateCount cs
  | .backward :: cs => adjointGateCount cs

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The matrix of an instruction, interpreting forward queries as `U` and backward queries as
`Uᴴ`. -/
noncomputable def instructionMatrix (U : Matrix H H ℂ) : AdjointStep H → Matrix H H ℂ
  | .gate V => V
  | .forward => U
  | .backward => Uᴴ

/-- The product of the instruction matrices in list order, with the empty word evaluating to the
identity. -/
noncomputable def evaluate (U : Matrix H H ℂ) : List (AdjointStep H) → Matrix H H ℂ
  | [] => 1
  | c :: cs => instructionMatrix U c * evaluate U cs

/-- Exchanging all query directions has the same evaluation as replacing the oracle by its
conjugate transpose. -/
theorem evaluate_swapQueries (U : Matrix H H ℂ) (cs : List (AdjointStep H)) :
    evaluate U (cs.map swapQueries) = evaluate Uᴴ cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [evaluate, instructionMatrix, swapQueries, ih]

omit [Fintype H] [DecidableEq H] in

/-- Exchanging forward and backward queries preserves the oracle query count. -/
@[simp] theorem adjointQueryCount_swapQueries (cs : List (AdjointStep H)) :
    adjointQueryCount (cs.map swapQueries) = adjointQueryCount cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [swapQueries, adjointQueryCount, ih]

omit [Fintype H] [DecidableEq H] in

/-- Exchanging forward and backward queries preserves the fixed-gate count. -/
@[simp] theorem adjointGateCount_swapQueries (cs : List (AdjointStep H)) :
    adjointGateCount (cs.map swapQueries) = adjointGateCount cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [swapQueries, adjointGateCount, ih]

end Qatlib.Concepts.CoherentSim.CoherentOAA
