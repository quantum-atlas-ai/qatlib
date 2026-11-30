/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MinorClosed10.MainResults.VertexFormulas
public import Qatlib.Papers.MinorClosed10.MainResults.SearchSum
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # Full original vertex-cover targets and numerical search-sum boundary checks

These tests use actual graph constructors and true sums. The latter are
partial mathematical support and do not assert a quantum search algorithm.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace QatlibTests.Papers.MinorClosed10.VertexRows
open Qatlib.Papers.MinorClosed10.MainResults
open Qatlib.Papers.MinorClosed10.MainResults

/-- The complete immutable Proposition4.1 conjunction holds on the actual pinned graph constructors. -/
theorem wholeOriginal :
    (∀ k : ℕ, vc (PathGraph k) = (((k+1)/2 : ℕ) : ℕ∞)) ∧
    (∀ d1 d2 d3 : ℕ, Even d1 → Even d2 → Even d3 →
      vc (ClawGraph d1 d2 d3) = (((d1+d2+d3)/2 : ℕ) : ℕ∞)) ∧
    (∀ d1 d2 d3 : ℕ, (Odd d1 ∨ Odd d2 ∨ Odd d3) →
      vc (ClawGraph d1 d2 d3) = ((1+d1/2+d2/2+d3/2 : ℕ) : ℕ∞)) :=
  VertexFormulas.proposition41

/-- A zero-edge path really has no vertex-cover cost. -/
theorem zeroPath : vc (PathGraph 0) = 0 := by
  simpa using VertexFormulas.pathFormula 0

/-- The ordinary three-leaf claw has minimum cover size one. -/
theorem ordinaryClaw : vc (ClawGraph 1 1 1) = 1 := by
  simpa using VertexFormulas.oddFormula 1 1 1 (Or.inl (by decide))

/-- Three even branches of length two require three distinct cover vertices. -/
theorem evenClaw : vc (ClawGraph 2 2 2) = 3 := by
  simpa using VertexFormulas.evenFormula 2 2 2 (by decide) (by decide) (by decide)

/-- An actual mixed-parity claw needs the centre and two additional vertices. -/
theorem mixedClaw : vc (ClawGraph 1 2 2) = 3 := by
  simpa using VertexFormulas.oddFormula 1 2 2 (Or.inl (by decide))

/-- The enlarged old zero-length branch domain is included in the genuine even formula. -/
theorem emptyBranches : vc (ClawGraph 0 0 0) = 0 := by
  simpa using VertexFormulas.evenFormula 0 0 0 (by decide) (by decide) (by decide)

/-- The full numerical extraction sum bound holds also when either parameter is zero. -/
theorem actualSum (N K : ℕ) :
    ∑ j ∈ Finset.range K, Real.sqrt ((N : ℝ)/((j+1 : ℕ) : ℝ)) ≤
      2*Real.sqrt ((N : ℝ)*(K : ℝ)) := SearchSum.scaledSum N K

end QatlibTests.Papers.MinorClosed10.VertexRows
