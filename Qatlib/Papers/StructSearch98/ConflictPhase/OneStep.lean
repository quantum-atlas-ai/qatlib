/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A single step for fully constrained 1-SAT

[Hogg1998], Eqs. (2)–(4) and (7), pp. 2473–2474, give a phase
followed by Hamming-distance mixing. Here each variable has one
prescribed value and the number of variables is odd, so the odd-clause
kernel has no residual global phase. Summing the local kernels proves
that the normalized output is supported on the unique solution.

* [Hogg, 1998](https://doi.org/10.1103/PhysRevLett.80.2473)
-/

namespace Qatlib.Papers.StructSearch98

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The contribution of a single unary clause and a single mixing coordinate. -/
noncomputable def phaseWeight (solution output input : Bool) : ℂ :=
  (if input = solution then 1 else Complex.I) *
    (if input = output then 1 else -Complex.I)

/-- Summing one coordinate gives two for agreement and zero for disagreement. -/
theorem sum_phase_weight (solution output : Bool) :
    (∑ input : Bool, phaseWeight solution output input) =
      if output = solution then 2 else 0 := by
  rw [Fintype.sum_bool]
  cases solution <;> cases output <;>
    norm_num [phaseWeight, mul_neg, Complex.I_mul_I]

variable [DecidableEq ι]

/-- The phase-mixed amplitude from a uniform input in the fully constrained model. -/
noncomputable def amplitude (solution output : ι → Bool) : ℂ :=
  (∑ input : ι → Bool, ∏ i, phaseWeight (solution i) (output i) (input i)) /
    (2 : ℂ) ^ Fintype.card ι

/-- The fully constrained odd-clause kernel gives exactly the solution basis state. -/
theorem amplitude_eq_delta (solution output : ι → Bool) :
    amplitude solution output = if output = solution then 1 else 0 := by
  classical
  unfold amplitude
  rw [← Fintype.prod_sum]
  simp only [sum_phase_weight]
  by_cases h : output = solution
  · subst output
    simp [div_self, pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)]
  · have hw : ∃ i, output i ≠ solution i := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i, hi⟩ := hw
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_div, ite_eq_right h]

end Qatlib.Papers.StructSearch98
