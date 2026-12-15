/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Calculus.MeanValue
import Qatlib.Concepts.Circuit.Synthesis.PhaseErrorBound.PhaseErrorSum.MarkovBrothers
import Mathlib.Tactic.Linarith

/-!
# Even polynomial bounds on the squared spectral interval

The even branch of Lemma 6.3 writes the input polynomial as `p(x)=q(x²)`.
On `[0,1]`, the square root transports the amplitude bound to `q`.
The polynomial `q.divX` is the divided difference with the proper value
at zero. Two applications of the interval Markov bound control both
derivatives.

## References

* [ChiaEtAl2022]
-/

@[expose] public section

open Polynomial
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

namespace Qatlib.Papers.LowRankMatrix19

/-- At a nonzero point, removing the constant coefficient and dividing
by the indeterminate agrees with the divided difference of evaluations. -/
theorem eval_divX_of_ne_zero (q : ℝ[X]) {x : ℝ} (hx : x ≠ 0) :
    q.divX.eval x = (q.eval x - q.eval 0) / x := by
  apply (eq_div_iff hx).mpr
  have h := congrArg (Polynomial.eval x) (X_mul_divX_add q)
  rw [mul_comm]
  exact eq_sub_of_add_eq (by
    simpa only [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero] using h)

/-- The polynomial divided difference takes the derivative value at zero. -/
theorem eval_divX_zero (q : ℝ[X]) :
    q.divX.eval 0 = q.derivative.eval 0 := by
  simp [← coeff_zero_eq_eval_zero, coeff_divX, coeff_derivative]

private theorem even_amplitude_le (q : ℝ[X])
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval (x ^ 2)| ≤ 1)
    (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : |q.eval y| ≤ 1 := by
  have hroot : Real.sqrt y ∈ Set.Icc (-1 : ℝ) 1 := by
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (Real.sqrt_nonneg _),
      (Real.sqrt_le_sqrt hy.2).trans_eq Real.sqrt_one⟩
  simpa only [Real.sq_sqrt hy.1] using h (Real.sqrt y) hroot

/-- The real even branch of Lemma 6.3 on the squared spectral interval.
If `p(x) = q(x²)` is bounded by one on `[-1,1]`, the four bounds on
`q`, `q'`, the divided difference and its derivative are `1`, `d²`,
`d²` and `d⁴` for `d = deg p`. -/
theorem evenParity_dividedDifference_bounds (q : ℝ[X])
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval (x ^ 2)| ≤ 1) :
    let d : ℝ := (q.comp (X ^ 2)).natDegree
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |q.eval x| ≤ 1 ∧ |q.derivative.eval x| ≤ d ^ 2 ∧
        |q.divX.eval x| ≤ d ^ 2 ∧ |q.divX.derivative.eval x| ≤ d ^ 4 := by
  let D : ℝ := q.natDegree
  have hb := even_amplitude_le q h
  have hderiv (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      |q.derivative.eval x| ≤ 4 * D ^ 2 := by
    simpa only [D, mul_one] using
      markov_brothers_unit_deriv_le le_rfl zero_le_one hb x hx
  have hbar (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      |q.divX.eval x| ≤ 4 * D ^ 2 := by
    by_cases hzero : x = 0
    · rw [hzero, eval_divX_zero]
      exact hderiv 0 ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hzero)
      have hM := norm_image_sub_le_of_norm_deriv_le_segment'
        (a := (0 : ℝ)) (b := 1) (f := q.eval) (f' := q.derivative.eval)
        (fun z _ => (q.hasDerivAt z).hasDerivWithinAt)
        (fun z hz => by rw [Real.norm_eq_abs]; exact hderiv z (Set.Ico_subset_Icc_self hz))
        x hx
      rw [Real.norm_eq_abs, sub_zero] at hM
      rw [eval_divX_of_ne_zero q hzero, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact hM
  have hbarDeriv (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      |q.divX.derivative.eval x| ≤ (4 * D ^ 2) * (4 * D ^ 2) :=
    markov_brothers_unit_deriv_le q.natDegree_divX_le (by positivity) hbar x hx
  have hdegree : ((q.comp (X ^ 2)).natDegree : ℝ) = 2 * D := by
    simp [Polynomial.natDegree_comp, D, mul_comm]
  dsimp only
  intro x hx
  refine ⟨hb x hx, ?_, ?_, ?_⟩
  · rw [hdegree]
    nlinarith only [hderiv x hx]
  · rw [hdegree]
    nlinarith only [hbar x hx]
  · rw [hdegree]
    nlinarith only [hbarDeriv x hx]

end Qatlib.Papers.LowRankMatrix19
