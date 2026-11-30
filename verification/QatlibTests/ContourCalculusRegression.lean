/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.OpCalculus.ContourCalc.ClosedPanelEstimates
import Qatlib.Foundations.OpCalculus.ContourCalc.HilbertSeparation
import Qatlib.Foundations.OpCalculus.ContourCalc.OperatorFieldGram
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases

/-!
# Concrete consumers of Hilbert space contour calculus

The witnesses include the resolvent of a nonzero operator, a Gram compression
with nonidentity multiplier, a positively oriented square, and a midpoint
rule with a nonzero quadratic moment defect.
-/

noncomputable section

open Qatlib.Foundations.OpCalculus.ContourCalc
open Qatlib.Foundations.OpCalculus.ContourCalc.PolygonWinding
open Qatlib.Foundations.OpCalculus.ContourCalc
open MeasureTheory ContinuousLinearMap
open scoped InnerProduct BigOperators

/-- The identity operator on the complex line has a two-sided resolvent at three
with norm at most one half. -/
theorem complex_line_resolvent :
    ∃ R : ℂ →L[ℂ] ℂ, shiftedOperator (1 : ℂ →L[ℂ] ℂ) 3 * R = 1 ∧
      R * shiftedOperator (1 : ℂ →L[ℂ] ℂ) 3 = 1 ∧ ‖R‖ ≤ 2⁻¹ := by
  apply hilbert_resolvent_of_separation _ _ (by norm_num)
  rintro _ ⟨x, hx, rfl⟩
  norm_num [inner_self_eq_norm_sq_to_K, hx]

/-- At the shift one the same operator has no right inverse. -/
theorem complex_line_singular :
    ¬ ∃ R : ℂ →L[ℂ] ℂ, shiftedOperator (1 : ℂ →L[ℂ] ℂ) 1 * R = 1 := by
  rintro ⟨R, hR⟩
  have h := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) hR
  simp [shiftedOperator, one_def] at h

/-- A constant identity factor on a unit point mass compresses the negative
identity multiplier to the negative identity on the complex line. -/
theorem negative_identity_gram_moment :
    let μ : Measure (Fin 1) := Measure.dirac 0
    let F : C(Fin 1, ℂ →L[ℂ] ℂ) := 1
    let B : C(Fin 1, ℂ →L[ℂ] ℂ) := -1
    (∀ x, ‖gramAnalysis μ F x‖ = ‖x‖) ∧ ‖operatorMultiplier μ B‖ ≤ 1 ∧
      (gramAnalysis μ F)† ∘L operatorMultiplier μ B ∘L gramAnalysis μ F = -1 := by
  dsimp only
  have h := normalized_gram_dilation (Measure.dirac (0 : Fin 1))
    (1 : C(Fin 1, ℂ →L[ℂ] ℂ)) (-1 : C(Fin 1, ℂ →L[ℂ] ℂ))
    (by simp [one_def, adjoint_id]) (fun _ => by simp [one_def])
  exact ⟨h.1, h.2.1, by simpa [one_def, adjoint_id] using h.2.2 1⟩

/-- The successive vertices of a counterclockwise square enclosing the origin. -/
private def squareVertices : Fin 4 → ℂ :=
  ![1 + Complex.I, -1 + Complex.I, -1 - Complex.I, 1 - Complex.I]

/-- Integrating the scalar resolvent along the square gives winding one. -/
theorem square_winding : straightEdgeWinding squareVertices (Equiv.addRight 1) 0 = 1 := by
  rw [straight_edge_winding_eq_crossings _ _ _ 1 one_ne_zero]
  · simp only [sub_zero, mul_one, Fin.sum_univ_four]
    norm_num [squareVertices, Equiv.addRight, crossingSign, crossingReal, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
  · intro j
    fin_cases j <;> norm_num [squareVertices, Complex.add_im, Complex.sub_im]
  · intro j
    fin_cases j <;>
      norm_num [squareVertices, Equiv.addRight, crossingReal, Complex.add_im, Complex.sub_im,
        Complex.add_re, Complex.sub_re, Complex.neg_im, Complex.neg_re]

/-- The midpoint rule has a nonzero second-moment defect on the reference interval. -/
theorem midpoint_quadratic_defect :
    rationalMomentDefect 1 (fun _ => 0) (fun _ => 2) 2 = (2 / 3 : ℚ) := by
  norm_num [rationalMomentDefect, rationalReferenceMoment, Nat.even_iff, Fin.sum_univ_one]

/-- A certified midpoint rule controls two oriented quadratic panel integrals
by a uniform moment tolerance and a unit coefficient budget. -/
theorem midpoint_oriented_panel_error :
    ‖(∑ j : Fin 2, (if j = 0 then 1 else Complex.I) •
      (∫ t in (-1 : ℝ)..1, (t ^ 2 : ℝ) • (1 : ℂ)))‖ ≤ 4 / 3 := by
  let c : Fin 2 → Fin 3 → ℂ := fun _ => ![0, 0, 1]
  have h := certified_panel_sum_error
    (J := Fin 2) (fun _ => 1) (fun _ => 2) (fun _ _ => 0) (fun _ _ => 2)
    c (fun _ t => (t ^ 2 : ℝ) • (1 : ℂ)) (fun j => if j = 0 then 1 else Complex.I)
    0 1 (2 / 3) (fun _ => by
      simp only [rationalPositiveMomentCheck, rationalMomentCheck, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨⟨by norm_num, by norm_num, fun _ => by norm_num, fun _ => by norm_num⟩, ?_⟩
      intro k
      fin_cases k <;>
        norm_num [rationalMomentDefect, rationalReferenceMoment, Nat.even_iff, Fin.sum_univ_one])
    (fun _ => ((continuous_id.pow 2).smul continuous_const).intervalIntegrable _ _)
    (fun _ => by
      change (∑ k : Fin 3, ‖(![0, 0, 1] : Fin 3 → ℂ) k‖) ≤ 1
      simp [Fin.sum_univ_three])
    (fun _ t _ => by
      simp [finiteVectorPolynomial, c, Fin.sum_univ_three])
  simpa [Fin.sum_univ_two, show (2 / 3 : ℝ) + 2 / 3 = 4 / 3 by norm_num] using h

#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.numerical_range_adjoint
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.hilbert_resolvent_of_separation
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.resolvent_perturbation_le
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.hilbert_resolvent_pair_of_separation
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.operator_multiplier_pow_ae
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.operator_multiplier_norm_le
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.operator_multiplier_positive
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.gram_density_positive
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.gram_power_moment
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.normalized_gram_dilation
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.straight_edge_winding_eq_crossings
#print axioms Qatlib.Foundations.OpCalculus.ContourCalc.certified_panel_sum_error
#print axioms complex_line_resolvent
#print axioms complex_line_singular
#print axioms negative_identity_gram_moment
#print axioms square_winding
#print axioms midpoint_quadratic_defect
#print axioms midpoint_oriented_panel_error
