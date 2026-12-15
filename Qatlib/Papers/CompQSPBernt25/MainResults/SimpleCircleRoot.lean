/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# A simple boundary root of a canonical complement

The degree-one pair `(1+z)/2`, `(1-z)/2` has a simple root of the complement
at `z = 1`. In §2.1 of
[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2)
the even multiplicity belongs to the Laurent polynomial gap. The polynomial
complement itself carries half of that multiplicity.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- The normalized degree-one pair meets the hypotheses of Problem 1 and its
canonical complement has a simple unit-circle root. -/
theorem canonical_complement_simple_circle_root :
    ∃ P Q : ℂ[X], P.natDegree = 1 ∧ P.coeff 0 ≠ 0 ∧ Q.natDegree = 1 ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) ∧ BoundaryCanonical P Q 1 ∧
      Q.rootMultiplicity 1 = 1 := by
  let a : ℂ := ((1/2 : ℝ) : ℂ)
  let P : ℂ[X] := C a * (X + C 1)
  let Q : ℂ[X] := C (-a) * (X - C 1)
  have ha : a ≠ 0 := by norm_num [a]
  have hm : -a ≠ 0 := neg_ne_zero.mpr ha
  have hnorm : ‖a‖ = (1/2 : ℝ) := by
    norm_num [a, Complex.norm_real, Real.norm_eq_abs]
  have hP (z : ℂ) : P.eval z = a*(z+1) := by simp [P]
  have hQ (z : ℂ) : Q.eval z = -a*(z-1) := by simp [Q]
  have hdP : P.natDegree = 1 := by
    rw [show P = C a * (X + C 1) by rfl, natDegree_C_mul ha, natDegree_X_add_C]
  have hdQ : Q.natDegree = 1 := by
    rw [show Q = C (-a) * (X - C 1) by rfl, natDegree_C_mul hm, natDegree_X_sub_C]
  have hs (z : ℂ) (hz : ‖z‖ = 1) : ‖P.eval z‖^2 + ‖Q.eval z‖^2 = 1 := by
    have hxy : z.re*z.re + z.im*z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    have hsum : ‖z+1‖^2 + ‖z-1‖^2 = 4 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero]
      nlinarith
    rw [hP, hQ, norm_mul, norm_mul, norm_neg, hnorm, mul_pow, mul_pow]
    nlinarith
  have hqzero : Q.eval 0 = a := by rw [hQ, zero_sub, neg_mul_neg, mul_one]
  have hpzero : P.eval 0 = a := by rw [hP, zero_add, mul_one]
  refine ⟨P, Q, hdP, ?_, hdQ, ?_, ?_, ?_⟩
  · rwa [coeff_zero_eq_eval_zero, hpzero]
  · intro z hz
    nlinarith [hs z hz, norm_nonneg (P.eval z), sq_nonneg ‖Q.eval z‖]
  · refine ⟨hdQ.le, hs, Or.inr ⟨?_, ?_, ?_⟩⟩
    · rw [hqzero]; norm_num [a]
    · rw [hqzero]; simp [a]
    · intro z hz
      rw [hQ]
      apply mul_ne_zero hm
      refine sub_ne_zero.mpr fun h => ?_
      simp [h] at hz
  · rw [← Polynomial.count_roots, show Q = C (-a) * (X - C 1) by rfl,
      roots_C_mul _ hm, roots_X_sub_C]
    simp

end Qatlib.Papers.CompQSPBernt25.MainResults
