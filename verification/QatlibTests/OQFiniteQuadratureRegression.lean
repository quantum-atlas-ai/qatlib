/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.OpCalculus.ContourCalc.NumericalRange
public import Qatlib.Foundations.OpCalculus.ContourCalc.ResolventBound
public import Qatlib.Concepts.MatrixContour.ContourCalc.MatrixResolvent
public import Qatlib.Concepts.MatrixContour.ContourCalc.ContourModel
public import Qatlib.Concepts.MatrixContour.ContourCalc.LocalResolventApproximation
public import Qatlib.Papers.CrouzeixLS26.LayerDilation.ActualPolynomialPanelGauss
public import Qatlib.Papers.CrouzeixLS26.LayerDilation.PanelGaussTable
public import Qatlib.Foundations.OpCalculus.ContourCalc.ApproximateMomentRule
public import Qatlib.Foundations.OpCalculus.ContourCalc.RationalMomentCertificate

@[expose] public section

open Qatlib.Concepts.MatrixContour.ContourCalc
open Qatlib.Foundations.OpCalculus.ContourCalc
open Qatlib.Papers.CrouzeixLS26.LayerDilation
open Qatlib.Papers.CrouzeixLS26.LayerDilation.ContourGaussActualTable

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Qatlib.Foundations.PureStateMath MeasureTheory Set Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace QatlibTests.FiniteQuadratureRegression

/-- The identity or estimate `consume_rationalMomentCheck_sound` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_rationalMomentCheck_sound (Q K : ℕ) (node weight : Fin Q → ℚ) (η : ℚ)
    (hc : rationalMomentCheck Q K node weight η = true) :
    ∀ k : Fin (K+1), |rationalMomentDefect Q node weight k| ≤ η := by
  exact Qatlib.Foundations.OpCalculus.ContourCalc.rationalMomentCheck_sound Q K node weight η hc

/-- The identity or estimate `consume_rational_moment_vector_error` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_rational_moment_vector_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q K : ℕ) (node weight : Fin Q → ℚ) (η : ℚ)
    (hc : rationalMomentCheck Q K node weight η = true) (c : Fin (K+1) → E) :
    ‖(∫ t in (-1 : ℝ)..1, finiteVectorPolynomial K c t) -
      ∑ q, (weight q : ℝ) • finiteVectorPolynomial K c (node q : ℝ)‖ ≤
      (η : ℝ) * ∑ k, ‖c k‖ := by
  exact Qatlib.Foundations.OpCalculus.ContourCalc.rational_moment_vector_error Q K node weight η hc c

/-- The identity or estimate `consume_rational_positive_rule_error` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_rational_positive_rule_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q K : ℕ) (node weight : Fin Q → ℚ) (η : ℚ)
    (hc : rationalPositiveMomentCheck Q K node weight η = true)
    (c : Fin (K+1) → E) (f : ℝ → E) (e C : ℝ)
    (hf : IntervalIntegrable f volume (-1) 1) (hC : ∑ k, ‖c k‖ ≤ C)
    (happrox : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f t-finiteVectorPolynomial K c t‖ ≤ e) :
    ‖(∫ t in (-1 : ℝ)..1, f t) -
      ∑ q, (weight q : ℝ) • f (node q : ℝ)‖ ≤
      (2 + ∑ q, (weight q : ℝ)) * e + C * (η : ℝ) := by
  exact Qatlib.Foundations.OpCalculus.ContourCalc.rational_positive_rule_error Q K node weight η hc c f e C hf hC happrox

/-- The identity or estimate `consume_positive_moment_rule_error` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_positive_moment_rule_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q K : ℕ) (a b : ℝ) (node weight : Fin Q → ℝ) (c : Fin (K+1) → E)
    (f : ℝ → E) (e η C : ℝ) (hab : a ≤ b)
    (hnode : ∀ q, node q ∈ Icc a b) (hweight : ∀ q, 0 ≤ weight q)
    (hf : IntervalIntegrable f volume a b) (hη : 0 ≤ η)
    (hmoment : ∀ k : Fin (K+1),
      |(∫ t in a..b, t^(k : ℕ)) - ∑ q, weight q * (node q)^(k : ℕ)| ≤ η)
    (hC : ∑ k, ‖c k‖ ≤ C)
    (happrox : ∀ t ∈ Icc a b, ‖f t - finiteVectorPolynomial K c t‖ ≤ e) :
    ‖(∫ t in a..b, f t) - ∑ q, weight q • f (node q)‖ ≤
      ((b-a) + ∑ q, weight q) * e + C * η := by
  exact Qatlib.Foundations.OpCalculus.ContourCalc.positive_moment_rule_error Q K a b node weight c f e η C hab hnode hweight hf hη hmoment hC happrox

/-- The identity or estimate `consume_finite_vector_moment_error` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_finite_vector_moment_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q K : ℕ) (a b : ℝ) (node weight : Fin Q → ℝ) (c : Fin (K+1) → E)
    (η : ℝ) (hmoment : ∀ k : Fin (K+1),
      |(∫ t in a..b, t^(k : ℕ)) - ∑ q, weight q * (node q)^(k : ℕ)| ≤ η) :
    ‖(∫ t in a..b, finiteVectorPolynomial K c t) -
      ∑ q, weight q • finiteVectorPolynomial K c (node q)‖ ≤ η * ∑ k, ‖c k‖ := by
  exact Qatlib.Foundations.OpCalculus.ContourCalc.finite_vector_moment_error Q K a b node weight c η hmoment

/-- The identity or estimate `consume_local_resolvent_approximation` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_local_resolvent_approximation
    {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (z₀ z : ℂ) (r : ℝ) (m : ℕ)
    (hr : 0 < r)
    (hsep₀ : ∀ w ∈ matrixNumericalRange A, r ≤ ‖z₀ - w‖)
    (hsepz : ∀ w ∈ matrixNumericalRange A, r ≤ ‖z - w‖)
    (hnear : ‖z - z₀‖ ≤ r / 8) :
    matrixResolvent A z - localResolventPolynomial A z₀ m z =
      matrixResolvent A z * (-(z - z₀) • matrixResolvent A z₀) ^ (m + 1) ∧
    ‖matrixResolvent A z - localResolventPolynomial A z₀ m z‖ ≤
      r⁻¹ * (1 / 8 : ℝ) ^ (m + 1) := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.local_resolvent_approximation A z₀ z r m hr hsep₀ hsepz hnear

/-- The identity or estimate `consume_uniform_polynomial_panel_gauss` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_uniform_polynomial_panel_gauss (Q : ℕ) (a h : ℝ) (hQ : 1 ≤ Q) (hh : 0 < h) :
    ∃ node weight : Fin Q → ℝ,
      (∀ q, node q ∈ Icc a (a+h)) ∧ (∀ q, 0 < weight q) ∧ (∑ q, weight q) = h ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
        (p : Polynomial ℂ) (z₀ u : ℂ) (r M : ℝ) (d m : ℕ),
        0 < r → h ≤ r/4 → ‖u‖ ≤ 1 → p.natDegree ≤ d → 0 ≤ M → d+m ≤ 2*Q-1 →
        (∀ t ∈ Icc a (a+h), ∀ w ∈ matrixNumericalRange A, r ≤ ‖contourPanel z₀ u a h t-w‖) →
        (∀ t ∈ Icc a (a+h), ‖p.eval (contourPanel z₀ u a h t)‖ ≤ M) →
        (∫ t in a..a+h, p.eval (contourPanel z₀ u a h t) •
          localResolventPolynomial A z₀ m (contourPanel z₀ u a h t)) =
          ∑ q, weight q • (p.eval (contourPanel z₀ u a h (node q)) •
            localResolventPolynomial A z₀ m (contourPanel z₀ u a h (node q))) ∧
        ‖(∫ t in a..a+h, p.eval (contourPanel z₀ u a h t) •
            matrixResolvent A (contourPanel z₀ u a h t)) -
          ∑ q, weight q • (p.eval (contourPanel z₀ u a h (node q)) •
            matrixResolvent A (contourPanel z₀ u a h (node q)))‖ ≤
          2*h*(M*r⁻¹*(1/8 : ℝ)^(m+1)) := by
  exact Qatlib.Papers.CrouzeixLS26.LayerDilation.uniform_polynomial_panel_gauss Q a h hQ hh

/-- The identity or estimate `consume_uniform_actual_gauss_table` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_uniform_actual_gauss_table {K : Type} [Fintype K] (Q : ℕ) (a h : K → ℝ)
    (hQ : 1 ≤ Q) (hh : ∀ i, 0 < h i) :
    ∃ node weight : K → Fin Q → ℝ,
      (∀ i q, node i q ∈ Icc (a i) (a i+h i)) ∧
      (∀ i q, 0 < weight i q) ∧ (∀ i, ∑ q, weight i q = h i) ∧
      ∀ (T : Type) [Fintype T] [DecidableEq T] (A : Matrix T T ℂ) (p : Polynomial ℂ)
        (z₀ u c : K → ℂ) (r M : ℝ) (d m : ℕ),
        0 < r → (∀ i, h i ≤ r/4) → (∀ i, ‖u i‖ ≤ 1) → p.natDegree ≤ d → 0 ≤ M →
        d+m ≤ 2*Q-1 →
        (∀ i t, t ∈ Icc (a i) (a i+h i) → ∀ w ∈ matrixNumericalRange A,
          r ≤ ‖contourPanel (z₀ i) (u i) (a i) (h i) t-w‖) →
        (∀ i t, t ∈ Icc (a i) (a i+h i) →
          ‖p.eval (contourPanel (z₀ i) (u i) (a i) (h i) t)‖ ≤ M) →
        ‖(∑ i, ∑ q, ((c i*(weight i q : ℂ))*
            p.eval (contourPanel (z₀ i) (u i) (a i) (h i) (node i q))) •
              matrixResolvent A (contourPanel (z₀ i) (u i) (a i) (h i) (node i q))) -
          (∑ i, c i • (∫ t in (a i)..(a i+h i),
            p.eval (contourPanel (z₀ i) (u i) (a i) (h i) t) •
              matrixResolvent A (contourPanel (z₀ i) (u i) (a i) (h i) t)))‖ ≤
          ∑ i, ‖c i‖*(2*h i*(M*r⁻¹*(1/8 : ℝ)^(m+1))) := by
  exact Qatlib.Papers.CrouzeixLS26.LayerDilation.ContourGaussActualTable.uniform_actual_gauss_table Q a h hQ hh

/-- The actual rational table checks exact constant and linear moments. -/
theorem midpoint_exact_degree_one :
    rationalPositiveMomentCheck 1 1 (fun _ => 0) (fun _ => 2) 0 = true := by
  norm_num [rationalPositiveMomentCheck, rationalMomentCheck, rationalMomentDefect,
    rationalReferenceMoment, Fin.forall_fin_succ, Fin.sum_univ_succ]

/-- Exact degree-one success does not certify the quadratic moment. -/
theorem midpoint_rejects_degree_two :
    rationalMomentCheck 1 2 (fun _ => 0) (fun _ => 2) 0 = false := by
  norm_num [rationalPositiveMomentCheck, rationalMomentCheck, rationalMomentDefect,
    rationalReferenceMoment, Fin.forall_fin_succ, Fin.sum_univ_succ]

/-- The plain finite moment interface retains empty tables at sufficient tolerance. -/
theorem empty_plain_moment :
    rationalMomentCheck 0 0 (fun _ => 0) (fun _ => 0) 2 = true := by
  norm_num [rationalPositiveMomentCheck, rationalMomentCheck, rationalMomentDefect,
    rationalReferenceMoment, Fin.forall_fin_succ, Fin.sum_univ_succ]

/-- A positive rule excludes empty data even when the plain moment check succeeds. -/
theorem empty_positive_rejected :
    rationalPositiveMomentCheck 0 0 (fun _ => 0) (fun _ => 0) 2 = false := by
  norm_num [rationalPositiveMomentCheck, rationalMomentCheck, rationalMomentDefect,
    rationalReferenceMoment, Fin.forall_fin_succ, Fin.sum_univ_succ]

/-- Negative tolerances are rejected by the actual finite arithmetic predicate. -/
theorem negative_tolerance_rejected :
    rationalMomentCheck 1 0 (fun _ => 0) (fun _ => 2) (-1) = false := by
  norm_num [rationalPositiveMomentCheck, rationalMomentCheck, rationalMomentDefect,
    rationalReferenceMoment, Fin.forall_fin_succ, Fin.sum_univ_succ]

/-- Approximate constant moments retain the actual mass, rather than forcing exact mass two. -/
theorem approximate_mass_is_not_exact :
    rationalPositiveMomentCheck 1 1 (fun _ => 0) (fun _ => (19/10 : ℚ)) (1/10) = true ∧
    (∑ _q : Fin 1, (19/10 : ℚ)) ≠ 2 := by
  norm_num [rationalPositiveMomentCheck, rationalMomentCheck, rationalMomentDefect,
    rationalReferenceMoment, Fin.forall_fin_succ, Fin.sum_univ_succ]

end QatlibTests.FiniteQuadratureRegression
