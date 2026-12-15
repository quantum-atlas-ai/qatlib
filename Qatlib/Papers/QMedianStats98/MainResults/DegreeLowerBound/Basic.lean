/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QMedianStats98.MainResults.Model.Basic
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.SharpMarkovDerivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The bounded-norm case of the first degree term

This module isolates the Markov-inequality argument for the bounded-norm case of Lemma 2.1 in
[NayakWu1998]. A large derivative at a point of `[-1, 1]`, together with a uniform bound
strictly below two, forces a degree of at least `sqrt(n / (12 * Δ))`.

## Main statements

* `lemma_2_1_case_a`: converts the derivative lower bound into the first square-root degree
  bound.

## References

[Nayak and Wu, 1998][NayakWu1998]
-/

set_option autoImplicit false
namespace Qatlib.Papers.QMedianStats98.MainResults.DegreeLowerBound
open Qatlib.Papers.QMedianStats98.MainResults.Model
open Qatlib.Concepts.QueryComplexity.DegreeMethod

/-- A polynomial of degree at most `d`, uniformly bounded by `0 ≤ C < 2` on `[-1, 1]`, has
`sqrt(n / (12 * Δ)) ≤ d` whenever its derivative has magnitude at least `n / (6 * Δ)` at a
point of that interval and `Δ > 0`. This is the bounded-norm case of Lemma 2.1 in
[NayakWu1998]. -/
theorem lemma_2_1_case_a {d n : ℕ} {Δ C : ℝ} (hΔ : 0 < Δ) (hC0 : 0 ≤ C) (hC2 : C < 2)
    (p : Polynomial ℝ) (hdeg : p.natDegree ≤ d)
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ C)
    {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hderiv : (n : ℝ) / (6 * Δ) ≤ |p.derivative.eval a|) :
    Real.sqrt ((n : ℝ) / (12 * Δ)) ≤ (d : ℝ) := by
  have hM := sharp_markov_derivative d p C hdeg hC0 hb a ha
  have h1 : (n : ℝ) / (6 * Δ) ≤ (d : ℝ) ^ 2 * C := le_trans hderiv hM
  have h2 : (d : ℝ) ^ 2 * C ≤ (d : ℝ) ^ 2 * 2 := by
    exact mul_le_mul_of_nonneg_left (le_of_lt hC2) (sq_nonneg (d : ℝ))
  have hkey : (n : ℝ) / (12 * Δ) ≤ (d : ℝ) ^ 2 := by
    have heq : (n : ℝ) / (12 * Δ) = ((n : ℝ) / (6 * Δ)) / 2 := by
      field_simp
      ring
    rw [heq]
    linarith
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  exact (Real.sqrt_le_iff).mpr ⟨hd0, hkey⟩

end Qatlib.Papers.QMedianStats98.MainResults.DegreeLowerBound
