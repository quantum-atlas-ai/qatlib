/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery.QueryCostOptimalDegree
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.QueryModelComparison

@[expose] public section

/-!
# Exact Boolean degree versus the optimal bounded-error query cost

[AaronsonBenDavidKothariRaoTal2020], Theorem 3, bounds the degree of every total
Boolean function in terms of the minimum cost of algorithms deciding it with error
at most one third. For a nonempty address register the finite full-input reader is
a feasible word for every truth table. At size zero the Boolean function is constant
and has degree zero.
-/

set_option autoImplicit false

open Qatlib.Papers.ApproxDegree20.MainResults.Definitions
open Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs

namespace Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery

/-- Reading all coordinates gives an actual admissible query count for every
Boolean truth table over a nonempty finite address type. -/
theorem full_reader_cost_feasible {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (f : (I → Bool) → Bool) : Fintype.card I ∈ feasibleQueryCounts f := by
  classical
  let E : Finset ((I × Bool) × (I → Bool)) := Finset.univ.filter (fun s => f s.2 = true)
  have resources := Reader.readAll_resources j
  refine ⟨I → Bool, inferInstance, inferInstance, Reader.readAll j,
    Ket ((j,false),fun _ => false), E, resources.1, normalized_ket _, ?_, resources.2.1⟩
  intro g
  rw [Reader.readAll_run, basis_probability]
  cases h : f g <;> norm_num [h, E]

/-- The degree of a Boolean function on zero variables is zero. A leaf with the
unique input's output computes it exactly. -/
theorem exact_degree_empty_input (f : (Fin 0 → Bool) → Bool) : exactDegree f = 0 := by
  let x : Fin 0 → Bool := Fin.elim0
  have h := tree_depth_ge_exactDegree (.halt (f x)) f (fun g => by
    have hg : g = x := Subsingleton.elim _ _
    simp [BoolQueryTree.Run, hg])
  exact Nat.eq_zero_of_le_zero h

/-- For every total Boolean function, its exact polynomial degree is bounded by
a universal constant times the square of its minimum bounded-error query count. -/
theorem degree_le_optimal_quantum_cost_sq {N : ℕ} (f : (Fin N → Bool) → Bool) :
    (exactDegree f : ℝ) ≤ (6 * (3 + 2 * Real.sqrt 2)) ^ 2 * (quantumQueryCost f : ℝ) ^ 2 := by
  cases N with
  | zero =>
    rw [exact_degree_empty_input f, Nat.cast_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  | succ n => exact degree_le_sq_quantumQueryCost f ⟨_, full_reader_cost_feasible (0 : Fin (n+1)) f⟩

end Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery
