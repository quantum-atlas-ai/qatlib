/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Aggregate
public import Qatlib.Papers.QAOABddOcc14.MainResults.StateModel

/-!
# Gate count of a bounded-occurrence QAOA layer

[QAOABddOcc14], Section I, Eqs. (4) and (6). A layer uses one diagonal
three-qubit phase for each present signed triple and one single-qubit
mixer rotation per wire. The count is in those gate units, excluding
uniform state preparation, measurement and native decomposition.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.LayerBudget

open Qatlib.Papers.QAOABddOcc14.MainResults
open scoped BigOperators

/-- The phase on a basis string contributed by one signed clause. -/
def clausePhase {n : ℕ} (I : E3Instance n) (γ : ℝ) (z : Basis n) (p : Triple n) : ℂ :=
  Complex.exp (-(Complex.I * (γ : ℂ)) * Complex.ofReal
    ((1 / 2 : ℝ) * ((I.d p : ℝ) * (bitSign z p.first : ℝ) *
      (bitSign z p.second : ℝ) * (bitSign z p.third : ℝ))))

/-- The product over the actually present phase gates equals the diagonal objective phase. -/
theorem phase_layer_amp {n : ℕ} (I : E3Instance n) (γ : ℝ) (z : Basis n) :
    (∏ p ∈ presentTriples I, clausePhase I γ z p) = phaseAmp I γ z := by
  let term (p : Triple n) : ℝ :=
    (I.d p : ℝ) * (bitSign z p.first : ℝ) * (bitSign z p.second : ℝ) *
      (bitSign z p.third : ℝ)
  have hsum : ∑ p ∈ presentTriples I, term p = ∑ p, term p := by
    simp only [presentTriples, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : I.d p = 0 <;> simp [term, hp]
  unfold clausePhase phaseAmp
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
  change Complex.exp (-(Complex.I * (γ : ℂ)) *
    Complex.ofReal (∑ p ∈ presentTriples I, (1 / 2 : ℝ) * term p)) =
    Complex.exp (-(Complex.I * (γ : ℂ)) *
      Complex.ofReal ((1 / 2 : ℝ) * ∑ p, term p))
  rw [← Finset.mul_sum, hsum]

/-- A chronological schedule with each clause phase followed in the second stage by each wire's
mixer. A right instruction names the clause phase; a left instruction names the wire mixer. -/
def layerWord {n : ℕ} (I : E3Instance n) : List (Fin n ⊕ Triple n) :=
  (presentTriples I).toList.map Sum.inr ++ List.ofFn (fun a : Fin n => Sum.inl a)

/-- The charged circuit produces the source state and uses exactly one gate per scheduled clause
and wire. The tensor-product mixer has the single-wire entries of the source. -/
theorem layer_amp_and_count {n : ℕ} (I : E3Instance n) (γ β : ℝ) (z : Basis n) :
    (∑ w : Basis n, mixAmp β z w * (∏ p ∈ presentTriples I, clausePhase I γ w p) *
      plusAmp n) = qaoaAmp I γ β z ∧ (layerWord I).length = n + I.numEquations := by
  constructor
  · simp_rw [phase_layer_amp, qaoaAmp]
  · simp [layerWord, presentCount, Nat.add_comm]

end Qatlib.Papers.QAOABddOcc14.LayerBudget
