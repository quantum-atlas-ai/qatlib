/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The centered-label hypergraph model

[SchmidhuberZlokapa2025Quartic], Definition 2. The planted edge bias is a
sum of products of centered label indicators. Averaging even one
unfixed label removes the bias exactly.
-/

@[expose] public section

namespace Qatlib.Concepts.MarginalSBM.MarginalModel

open scoped BigOperators

/-- A community indicator centered at its uniform mean. -/
noncomputable def centeredIndicator {k : Nat} (community label : Fin k) : ℝ :=
  (if label = community then 1 else 0) - (k : ℝ)⁻¹

/-- The centered indicator sums to zero over a uniform label space. -/
theorem sum_centered_indicator_eq_zero {k : Nat} (community : Fin k) :
    (∑ label, centeredIndicator community label) = 0 := by
  have nonzero : (k : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.zero_lt_of_lt community.isLt))
  unfold centeredIndicator
  rw [Finset.sum_sub_distrib]
  simp [nsmul_eq_mul, nonzero]

/-- The centered tensor entry from Equation (1). -/
noncomputable def edgeSignal {p k : Nat} (labels : Fin p → Fin k) : ℝ :=
  ∑ c, ∏ j, centeredIndicator c (labels j)

/-- With all other labels fixed, averaging the first label kills the signal. -/
theorem sum_with_free_label_eq_zero {p k : Nat} (fixed : Fin p → Fin k) :
    (∑ free, edgeSignal (Fin.cons free fixed)) = 0 := by
  unfold edgeSignal
  rw [Finset.sum_comm]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp_rw [← Finset.sum_mul, sum_centered_indicator_eq_zero, zero_mul, Finset.sum_const_zero]

/-- The baseline probability and bias regime of Definition 2. -/
structure BernoulliParameters where
  baseline : ℝ
  bias : ℝ
  baselinePositive : 0 < baseline
  baselineSmall : baseline < 1 / 2
  biasPositive : 0 < bias
  biasBound : bias < baseline

/-- Conditional planted edge probability for a given tuple of labels. -/
noncomputable def plantedProbability {p k : Nat} (parameters : BernoulliParameters)
    (labels : Fin p → Fin k) : ℝ :=
  parameters.baseline + parameters.bias * edgeSignal labels

/-- The sum over the unfixed label equals the sum under the null model. -/
theorem planted_marginal_matches_null {p k : Nat} (parameters : BernoulliParameters)
    (fixed : Fin p → Fin k) :
    (∑ free, plantedProbability parameters (Fin.cons free fixed)) =
      (k : ℝ) * parameters.baseline := by
  unfold plantedProbability
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_with_free_label_eq_zero]
  simp [nsmul_eq_mul]

/-- The model gives edge factors conditional on the planted labels, or
constant baseline factors in the null model. -/
noncomputable def independentEdgeMass {E : Type} [Fintype E]
    (probability : E → ℝ) (observed : E → Bool) : ℝ :=
  ∏ e, if observed e then probability e else 1 - probability e

end Qatlib.Concepts.MarginalSBM.MarginalModel
