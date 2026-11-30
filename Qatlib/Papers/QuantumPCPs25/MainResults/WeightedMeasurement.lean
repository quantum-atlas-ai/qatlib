/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

@[expose] public section

/-!
# The sampled energy-estimation measurement

For [BuhrmanHelsenWeggemans2025QuantumPCP], Lemma 9, retain the sampled
Hamiltonian term as part of the measurement outcome. For each term `H_i`,
the effects are `p_i H_i` and `p_i (I - H_i)`. They form a POVM independent
of the input state. The real trace identity of Equation (11) holds on
every trace-one input and gives the acceptance probability for mixed
density operators. Local circuit synthesis and its query cost are
separate from this matrix-level statement.

[Fixed preprint](https://arxiv.org/pdf/2403.04841v3#page=25)
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder

namespace Qatlib.Papers.QuantumPCPs25.MainResults.WeightedMeasurement

variable {I D : Type*} [Fintype I] [DecidableEq D]

/-- The effect for a sampled term and a Boolean accept/reject outcome. -/
def weightedEffect (p : I → ℝ) (H : I → Matrix D D ℂ) (i : I) (accept : Bool) :
    Matrix D D ℂ :=
  (p i : ℂ) • if accept then 1 - H i else H i

/-- The positive effects sum to the identity when the sampling weights are a probability law. -/
theorem weighted_effects_povm (p : I → ℝ) (H : I → Matrix D D ℂ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hH : ∀ i, (H i).PosSemidef) (hcomp : ∀ i, (1 - H i).PosSemidef) :
    (∀ i b, (weightedEffect p H i b).PosSemidef) ∧
      ∑ z : I × Bool, weightedEffect p H z.1 z.2 = 1 := by
  constructor
  · intro i b
    have hpi : (0 : ℂ) ≤ (p i : ℂ) := by exact_mod_cast hp i
    cases b
    · simpa [weightedEffect] using (hH i).smul hpi
    · simpa [weightedEffect] using (hcomp i).smul hpi
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, weightedEffect, Bool.false_eq_true, ite_false, ite_true,
      ← smul_add, sub_add_cancel]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

/-- The accepting effects add up to the complement of the weighted Hamiltonian. -/
theorem sum_accept_effects (p : I → ℝ) (H : I → Matrix D D ℂ) (hsum : ∑ i, p i = 1) :
    ∑ i, weightedEffect p H i true = 1 - ∑ i, (p i : ℂ) • H i := by
  simp only [weightedEffect, ite_true, smul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

variable [Fintype D]

/-- The accepting marginal has real trace one minus the weighted energy on a trace-one input,
as in [BuhrmanHelsenWeggemans2025QuantumPCP], Equation (11). -/
theorem accept_probability_eq_one_sub_energy (p : I → ℝ) (H : I → Matrix D D ℂ)
    (ρ : Matrix D D ℂ) (hsum : ∑ i, p i = 1) (hρ : ρ.trace = 1) :
    ∑ i, ((weightedEffect p H i true * ρ).trace).re =
      1 - (((∑ i, (p i : ℂ) • H i) * ρ).trace).re := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, sum_accept_effects p H hsum,
    sub_mul, one_mul, Matrix.trace_sub, hρ, Complex.sub_re, Complex.one_re]

end Qatlib.Papers.QuantumPCPs25.MainResults.WeightedMeasurement
