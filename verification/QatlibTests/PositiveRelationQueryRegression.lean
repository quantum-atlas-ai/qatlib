/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.AdversaryBounds.RelationBounds.CoherentRelationQuery
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Qubit
import Mathlib.Tactic.NormNum

/-!
# Positive relation queries on concrete promises

The parity relation on two-bit words has four edges, minimum degrees two, and maximum
load product one. A separate three-symbol promise has an edge-coordinate of product four.
-/

set_option warningAsError true

namespace QatlibTests.PositiveRelationQueryRegression

open Qatlib.Concepts.AdversaryBounds.RelationBounds
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge

/-- The complete relation between the two even-parity and the two odd-parity words. -/
private def parity : InputRelation Bool Bool Bool Bool where
  leftWord x _ := x
  rightWord y i := if i then !y else y
  edges := Finset.univ

example : parity.edges.card = 4 ∧ parity.minLeftDegree = 2 ∧ parity.minRightDegree = 2 ∧
    parity.maxLoadProduct = 1 := by decide

example : parity.maxLoadProduct ≤ 1 := by
  apply boolean_max_load_product_le_one parity
  · intro _ _ h
    exact congrFun h false
  · intro _ _ h
    exact congrFun h false
  · intro i x y _ h j hj
    cases i <;> cases j <;> cases x <;> cases y <;> simp_all [parity]

/-- A relation on a three-symbol alphabet in which all four edges change at the first
coordinate and some edges also change at the second coordinate. -/
private def ternary : InputRelation Bool Bool Bool (Fin 3) where
  leftWord x i := if i && x then 1 else 0
  rightWord y i := if i && !y then 1 else 2
  edges := Finset.univ

example : ternary.changes.card = 7 ∧ ternary.maxLoadProduct = 4 := by decide

/-- The Hadamard acting by a linear isometry on the two query coordinates. -/
private noncomputable def hadamard : EuclideanSpace ℂ Bool →ₗᵢ[ℂ] EuclideanSpace ℂ Bool where
  toLinearMap := (Matrix.toEuclideanCLM (𝕜 := ℂ) Hadamard).toLinearMap
  norm_map' := norm_toEuclideanCLM_of_mem_unitaryGroup hadamard_unitary

/-- The relative phase for a Boolean symbol, using identity and negation. -/
private noncomputable def phase (b : Bool) : ℂ ≃ₗᵢ[ℂ] ℂ :=
  if b then LinearIsometryEquiv.neg ℂ else LinearIsometryEquiv.refl ℂ ℂ

/-- A one-query parity circuit with Hadamard preparation and readout. -/
private noncomputable def program : CoherentQuery Bool Bool ℂ ℂ where
  symbolAction := phase
  initial := hadamard (toEuclidean_fromVec (Ket false))
  initial_norm := by
    rw [LinearIsometry.norm_map]
    exact (normalized_iff_norm_toEuclidean_fromVec (Ket false)).mp (normalized_ket false)
  interleave _ := LinearIsometryEquiv.refl ℂ _
  readout := hadamard

/-- The two parity classes produce the correct answer with certainty in the concrete circuit. -/
private theorem parity_correct :
    (∀ x, program.outcomeProbability (parity.leftWord x) 1 true ≤ 0) ∧
      (∀ y, program.outcomeProbability (parity.rightWord y) 1 false ≤ 0) := by
  have h (u : EuclideanSpace ℂ Bool) (i : Bool) :
      hadamard u i = ∑ j, Hadamard i j * u j := rfl
  constructor <;> intro b <;> cases b <;>
    simp [CoherentQuery.outcomeProbability, CoherentQuery.state, CoherentQuery.oracle, program,
      phase, parity, h, Ket, Hadamard, toEuclidean_fromVec, mul_neg,
      neg_mul]

/-- Every successful zero-error run of the parity circuit uses at least one query. The
separate correctness proof supplies a run attaining this bound. -/
theorem parity_one_query_bound (T : ℕ)
    (hl : ∀ x, program.outcomeProbability (parity.leftWord x) T true ≤ 0)
    (hr : ∀ y, program.outcomeProbability (parity.rightWord y) T false ≤ 0) :
    (1 : ℝ) ≤ T := by
  have hcounts : parity.minLeftDegree = 2 ∧ parity.minRightDegree = 2 ∧
      parity.maxLoadProduct = 1 := by decide
  have hp := program.query_lower_bound_exact parity T (ε := 0) (by norm_num) (by norm_num)
    hl hr (by decide)
  rw [hcounts.1, hcounts.2.1, hcounts.2.2] at hp
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [hs] at hp
  exact_mod_cast hp

#print axioms InputRelation.changed_sum_le
#print axioms boolean_max_load_product_le_one
#print axioms CoherentQuery.progress_step_le
#print axioms CoherentQuery.query_lower_bound_exact
#print axioms parity_one_query_bound

end QatlibTests.PositiveRelationQueryRegression
