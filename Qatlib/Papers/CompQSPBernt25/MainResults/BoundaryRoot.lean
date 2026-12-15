/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-!
# A degree-one complement with a simple boundary root

This example separates the boundary multiplicity of the complementary
polynomial from that of the Laurent residual in arXiv:2406.04246v2, §2.1.
-/

set_option autoImplicit false
set_option warningAsError true

open Polynomial
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- For `P = (1 + X)/2`, the input has degree one and nonzero constant term,
a canonical complement exists, and every degree-at-most-one complement has
a simple root at `1`. -/
theorem complementary_simple_boundary_root :
    let P : Polynomial ℂ := C (1 / 2) * (X - C (-1))
    P.natDegree = 1 ∧ P.eval 0 ≠ 0 ∧
      (∃ Q : Polynomial ℂ, BoundaryCanonical P Q 1) ∧
      ∀ Q : Polynomial ℂ, Q.natDegree ≤ 1 →
        (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) →
        Q.rootMultiplicity 1 = 1 := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [natDegree_C_mul (by norm_num : (1 / 2 : ℂ) ≠ 0), natDegree_X_sub_C]
  · norm_num [eval_mul, eval_sub]
  · let Q : Polynomial ℂ := C (-(1 / 2)) * (X - C 1)
    refine ⟨Q, ?_, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · dsimp [Q]
      rw [natDegree_C_mul (by norm_num : (-(1 / 2) : ℂ) ≠ 0), natDegree_X_sub_C]
    · intro z hz
      have hpar := parallelogram_law_with_norm ℂ z (1 : ℂ)
      simp only [hz, norm_one] at hpar
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num [norm_div]
      simp only [Q, eval_mul, eval_sub, eval_X, eval_C, sub_neg_eq_add, norm_mul, norm_neg, hhalf]
      nlinarith only [hpar]
    · norm_num [Q, eval_mul, eval_sub]
    · norm_num [Q, eval_mul, eval_sub]
    · intro z hz
      have hz1 : z ≠ 1 := by
        intro h
        simp [h] at hz
      simp only [Q, eval_mul, eval_sub, eval_X, eval_C, ne_eq, mul_eq_zero, neg_eq_zero]
      exact fun h => h.elim (by norm_num) (sub_ne_zero.mpr hz1)
  · intro Q hdeg hunit
    have hQ0 : Q ≠ 0 := by
      intro h
      have hm := hunit (-1) (by simp)
      norm_num [h, eval_mul, eval_sub] at hm
    have hQ1 : IsRoot Q 1 := by
      have hm := hunit 1 (by simp)
      norm_num [eval_mul, eval_sub] at hm
      exact hm
    have hpos := (rootMultiplicity_pos hQ0).mpr hQ1
    have hle : Q.rootMultiplicity 1 ≤ Q.natDegree := by
      rw [← count_roots]
      exact (Multiset.count_le_card _ _).trans (card_roots' Q)
    omega

end Qatlib.Papers.CompQSPBernt25.MainResults
