/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CrouzeixLS26.MainBound.DoubleLayerPolynomialNorm

@[expose] public section

open Qatlib.Concepts.MatrixContour.ContourCalc
open Qatlib.Concepts.MatrixContour.ContourCalc.ContourPolygonPrimitive
open Qatlib.Concepts.MatrixContour.ContourCalc.ContourPolygonResolventReduction
open Qatlib.Concepts.MatrixContour.ContourCalc.ContourPolynomialDivision
open Qatlib.Concepts.MatrixContour.ContourCalc.DoubleLayer
open Qatlib.Concepts.MatrixContour.ContourCalc.DoubleLayer.L2
open Qatlib.Concepts.MatrixContour.ContourCalc.PolygonWinding
open Qatlib.Foundations.OpCalculus.ContourCalc
open Qatlib.Foundations.OpCalculus.ContourCalc.DoubleLayer
open Qatlib.Foundations.OpCalculus.ContourCalc.DoubleLayer.L2
open Qatlib.Foundations.OpCalculus.ContourCalc.PolygonWinding
open Qatlib.Foundations.OpCalculus.PerturbTwo
open Qatlib.Papers.CrouzeixLS26.LayerDilation
open Qatlib.Papers.CrouzeixLS26.LayerDilation.ContourGaussActualTable
open Qatlib.Papers.CrouzeixLS26.MainBound
open Qatlib.Papers.CrouzeixLS26.MainBound.DoubleLayer

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Qatlib.Foundations.PureStateMath Matrix MeasureTheory Set ContinuousLinearMap
open scoped BigOperators Matrix.Norms.L2Operator InnerProduct Classical
namespace QatlibTests.SharpTwoContourRegression
noncomputable local instance {I : Type} [Fintype I] [DecidableEq I] : ENormedAddMonoid (Matrix I I ℂ) := NormedAddGroup.toENormedAddMonoid

section
/-- The identity or estimate `consume_recurrence_lower_bound` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_recurrence_lower_bound (κ C : ℝ) (m : ℕ → ℝ) (hκ : 1<κ)
    (hb : BddBelow (Set.range m)) (hstep : ∀ n,-C≤κ*m n-m (n+1)) :
    -C/(κ-1)≤m 0 := by
  exact Qatlib.Foundations.OpCalculus.PerturbTwo.recurrence_lower_bound κ C m hκ hb hstep
end

section
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
/-- The identity or estimate `consume_norm_attaining_equation` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_norm_attaining_equation (T : H →L[ℝ] H) (x : H)
    (hx : ‖x‖=1) (hTx : ‖T x‖=‖T‖) : (T†) (T x)=‖T‖^2 • x := by
  exact Qatlib.Foundations.OpCalculus.PerturbTwo.norm_attaining_equation T x hx hTx
end

section
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
/-- The identity or estimate `consume_perturbation_norm_le_two` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_perturbation_norm_le_two [FiniteDimensional ℝ H]
    (T : H →L[ℝ] H) (Q : K →L[ℝ] K) (V : H →L[ℝ] K)
    (hQ : ‖Q‖≤1) (hV : ∀ y,‖V y‖=‖y‖)
    (C : ℝ) (hE : ∀ n,‖perturbation T Q V n‖≤C)
    (hcomm : ∀ n,Commute (perturbation T Q V n) T) : ‖T‖≤2 := by
  exact Qatlib.Foundations.OpCalculus.PerturbTwo.perturbation_norm_le_two T Q V hQ hV C hE hcomm
end

section
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
/-- The identity or estimate `consume_complex_perturbation_norm_le_two` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_complex_perturbation_norm_le_two [FiniteDimensional ℂ H]
    (T : H →L[ℂ] H) (Q : K →L[ℂ] K) (V : H →L[ℂ] K)
    (hQ : ‖Q‖≤1) (hV : ∀ y,‖V y‖=‖y‖)
    (C : ℝ) (hE : ∀ n,‖complexPerturbation T Q V n‖≤C)
    (hcomm : ∀ n,Commute (complexPerturbation T Q V n) T) : ‖T‖≤2 := by
  exact Qatlib.Foundations.OpCalculus.PerturbTwo.complex_perturbation_norm_le_two T Q V hQ hV C hE hcomm
end

section
variable {I K : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
/-- The identity or estimate `consume_matrix_norm_le_two_mul_of_dilation` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_matrix_norm_le_two_mul_of_dilation
    (T : Matrix I I ℂ) (M : ℝ) (hM : 0<M)
    (Q : K →L[ℂ] K) (V : EuclideanSpace ℂ I →L[ℂ] K)
    (hQ : ‖Q‖≤1) (hV : ∀ y,‖V y‖=‖y‖) (C : ℝ)
    (hE : ∀ n,‖complexPerturbation (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (M⁻¹ • T)) Q V n‖≤C)
    (hcomm : ∀ n,Commute (complexPerturbation (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (M⁻¹ • T)) Q V n)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (M⁻¹ • T))) : ‖T‖≤2*M := by
  exact Qatlib.Foundations.OpCalculus.PerturbTwo.matrix_norm_le_two_mul_of_dilation T M hM Q V hQ hV C hE hcomm
end

section
variable {I : Type} [Fintype I] [DecidableEq I]
/-- The identity or estimate `consume_scalarAnchorHomotopy_separation_from_support` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_scalarAnchorHomotopy_separation_from_support
    {K J : Type} (A : Matrix I I ℂ) (q center : ℂ)
    (normal : K → ℂ) (bound : K → ℝ) (facet : J → K)
    (z₀ u : J → ℂ) (a h : J → ℝ) (δA δq : ℝ)
    (hA : ∀ k w, w ∈ matrixNumericalRange A → halfplaneValue (normal k) center w ≤ bound k-δA)
    (hq : ∀ k, halfplaneValue (normal k) center q ≤ bound k-δq)
    (hnormal : ∀ k, ‖normal k‖ ≤ 1)
    (hfacet : ∀ j t, t ∈ Icc (a j) (a j+h j) →
      halfplaneValue (normal (facet j)) center (contourPanel (z₀ j) (u j) (a j) (h j) t) = bound (facet j)) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ j t, t ∈ Icc (a j) (a j+h j) →
      ∀ w ∈ matrixNumericalRange (scalarAnchorHomotopy A q s),
        min δA δq ≤ ‖contourPanel (z₀ j) (u j) (a j) (h j) t-w‖ := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.scalarAnchorHomotopy_separation_from_support A q center normal bound facet z₀ u a h δA δq hA hq hnormal hfacet
end

section
/-- The identity or estimate `consume_support_panels_polynomial_raw` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_support_panels_polynomial_raw
    {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    (A : Matrix I I ℂ) (p : Polynomial ℂ) (q center : ℂ)
    (normal : K → ℂ) (bound : K → ℝ) (facet : J → K)
    (z₀ v : J → ℂ) (next : Equiv.Perm J)
    (hclosed : ∀ j, contourPanel (z₀ j) (v j) (-1) 2 1 =
      contourPanel (z₀ (next j)) (v (next j)) (-1) 2 (-1))
    (δA δq : ℝ) (hδA : 0 < δA) (hδq : 0 < δq)
    (hA : ∀ k w, w ∈ matrixNumericalRange A → halfplaneValue (normal k) center w ≤ bound k-δA)
    (hq : ∀ k, halfplaneValue (normal k) center q ≤ bound k-δq)
    (hnormal : ∀ k, ‖normal k‖ ≤ 1)
    (hfacetStart : ∀ j, halfplaneValue (normal (facet j)) center
      (contourPanel (z₀ j) (v j) (-1) 2 (-1)) = bound (facet j))
    (hfacetEnd : ∀ j, halfplaneValue (normal (facet j)) center
      (contourPanel (z₀ j) (v j) (-1) 2 1) = bound (facet j))
    (rotation : ℂ) (hrotation : rotation ≠ 0)
    (hstart : ∀ j, (panelStart q rotation (z₀ j) (v j) (-1) 2).im ≠ 0)
    (hsafe : ∀ j, (panelStart q rotation (z₀ j) (v j) (-1) 2).im*
        (panelEnd q rotation (z₀ j) (v j) (-1) 2).im < 0 →
      crossingReal (panelStart q rotation (z₀ j) (v j) (-1) 2)
        (panelEnd q rotation (z₀ j) (v j) (-1) 2) ≠ 0)
    (hcount : (∑ j, panelSign q rotation (z₀ j) (v j) (-1) 2 : ℤ) = 1) :
    (∑ j, (v j) • (∫ t in (-1 : ℝ)..1,
      p.eval (contourPanel (z₀ j) (v j) (-1) 2 t) •
        matrixResolvent A (contourPanel (z₀ j) (v j) (-1) 2 t))) =
      (2*(Real.pi : ℂ)*Complex.I) • Polynomial.aeval A p := by
  exact Qatlib.Papers.CrouzeixLS26.LayerDilation.support_panels_polynomial_raw A p q center normal bound facet z₀ v next hclosed δA δq hδA hδq hA hq hnormal hfacetStart hfacetEnd rotation hrotation hstart hsafe hcount
end

section
/-- The identity or estimate `consume_raw_support_polygon_moment_error` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_raw_support_polygon_moment_error
    {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    (Q d m : ℕ) (node weight : J → Fin Q → ℚ) (η : J → ℚ)
    (hc : ∀ j, rationalPositiveMomentCheck Q (d+m) (node j) (weight j) (η j) = true)
    (A : Matrix I I ℂ) (p : Polynomial ℂ) (q center : ℂ)
    (normal : K → ℂ) (bound : K → ℝ) (facet : J → K)
    (z₀ v : J → ℂ) (next : Equiv.Perm J)
    (hclosed : ∀ j, contourPanel (z₀ j) (v j) (-1) 2 1 =
      contourPanel (z₀ (next j)) (v (next j)) (-1) 2 (-1))
    (δA δq : ℝ) (hδA : 0 < δA) (hδq : 0 < δq)
    (hA : ∀ k w, w ∈ matrixNumericalRange A → halfplaneValue (normal k) center w ≤ bound k-δA)
    (hq : ∀ k, halfplaneValue (normal k) center q ≤ bound k-δq)
    (hnormal : ∀ k, ‖normal k‖ ≤ 1)
    (hfacetStart : ∀ j, halfplaneValue (normal (facet j)) center
      (contourPanel (z₀ j) (v j) (-1) 2 (-1)) = bound (facet j))
    (hfacetEnd : ∀ j, halfplaneValue (normal (facet j)) center
      (contourPanel (z₀ j) (v j) (-1) 2 1) = bound (facet j))
    (rotation : ℂ) (hrotation : rotation ≠ 0)
    (hstart : ∀ j, (panelStart q rotation (z₀ j) (v j) (-1) 2).im ≠ 0)
    (hsafe : ∀ j, (panelStart q rotation (z₀ j) (v j) (-1) 2).im*
        (panelEnd q rotation (z₀ j) (v j) (-1) 2).im < 0 →
      crossingReal (panelStart q rotation (z₀ j) (v j) (-1) 2)
        (panelEnd q rotation (z₀ j) (v j) (-1) 2) ≠ 0)
    (hcount : (∑ j, panelSign q rotation (z₀ j) (v j) (-1) 2 : ℤ) = 1)
    (M : ℝ) (hv : ∀ j, ‖v j‖ ≤ δA/8) (hp : p.natDegree ≤ d) (hM : 0 ≤ M)
    (hpbound : ∀ j t, t ∈ Icc (-1 : ℝ) 1 →
      ‖p.eval (contourPanel (z₀ j) (v j) (-1) 2 t)‖ ≤ M) :
    ‖(∑ x : J × Fin Q, rawRationalContourCoefficient p z₀ v node weight x •
        matrixResolvent A (rationalPolygonNode z₀ v node x)) -
      (2*(Real.pi : ℂ)*Complex.I) • Polynomial.aeval A p‖ ≤
      rationalPolygonError p z₀ v weight η δA M d m := by
  exact Qatlib.Papers.CrouzeixLS26.LayerDilation.raw_support_polygon_moment_error Q d m node weight η hc A p q center normal bound facet z₀ v next hclosed δA δq hδA hδq hA hq hnormal hfacetStart hfacetEnd rotation hrotation hstart hsafe hcount M hv hp hM hpbound
end

section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
/-- The identity or estimate `consume_polynomial_unit_contour_norm` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_polynomial_unit_contour_norm
    (A : Matrix I I ℂ) (z u : J → ℂ) (r : ℝ) (hr : 0<r)
    (hsep : ∀ (j : J) (t : PanelTime),∀ w∈matrixNumericalRange A,
      r≤‖contourPanel (z j) (u j) (-1) 2 (t : ℝ)-w‖)
    (hsupport : ∀ j w,w∈matrixNumericalRange A → 0≤(star (-Complex.I*u j)*(z j-w)).re)
    (hC : PolynomialCauchy A z u) (q : Polynomial ℂ)
    (hq : ∀ (j : J) (t : PanelTime),‖q.eval (contourPanel (z j) (u j) (-1) 2 (t : ℝ))‖≤1) :
    ‖Polynomial.aeval A q‖≤2 := by
  exact Qatlib.Papers.CrouzeixLS26.MainBound.DoubleLayer.polynomial_unit_contour_norm A z u r hr hsep hsupport hC q hq
end

section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
/-- The identity or estimate `consume_polynomial_contour_norm` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_polynomial_contour_norm
    (A : Matrix I I ℂ) (z u : J → ℂ) (r : ℝ) (hr : 0<r)
    (hsep : ∀ (j : J) (t : PanelTime),∀ w∈matrixNumericalRange A,
      r≤‖contourPanel (z j) (u j) (-1) 2 (t : ℝ)-w‖)
    (hsupport : ∀ j w,w∈matrixNumericalRange A → 0≤(star (-Complex.I*u j)*(z j-w)).re)
    (hC : PolynomialCauchy A z u) (p : Polynomial ℂ) (Mc : ℝ) (hMc : 0<Mc)
    (hp : ∀ (j : J) (t : PanelTime),‖p.eval (contourPanel (z j) (u j) (-1) 2 (t : ℝ))‖≤Mc) :
    ‖Polynomial.aeval A p‖≤2*Mc := by
  exact Qatlib.Papers.CrouzeixLS26.MainBound.DoubleLayer.polynomial_contour_norm A z u r hr hsep hsupport hC p Mc hMc hp
end

section
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
/-- The identity or estimate `consume_polynomialCauchy_of_support` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_polynomialCauchy_of_support
    (A : Matrix I I ℂ) (q0 center : ℂ)
    (normal : K → ℂ) (bound : K → ℝ) (facet : J → K)
    (z u : J → ℂ) (next : Equiv.Perm J)
    (hclosed : ∀ j,contourPanel (z j) (u j) (-1) 2 1=
      contourPanel (z (next j)) (u (next j)) (-1) 2 (-1))
    (δA δq : ℝ) (hδA : 0<δA) (hδq : 0<δq)
    (hA : ∀ k w,w∈matrixNumericalRange A → halfplaneValue (normal k) center w≤bound k-δA)
    (hq0 : ∀ k,halfplaneValue (normal k) center q0≤bound k-δq)
    (hnormal : ∀ k,‖normal k‖≤1)
    (hstartFace : ∀ j,halfplaneValue (normal (facet j)) center
      (contourPanel (z j) (u j) (-1) 2 (-1))=bound (facet j))
    (hendFace : ∀ j,halfplaneValue (normal (facet j)) center
      (contourPanel (z j) (u j) (-1) 2 1)=bound (facet j))
    (rotation : ℂ) (hrotation : rotation≠0)
    (hstart : ∀ j,(panelStart q0 rotation (z j) (u j) (-1) 2).im≠0)
    (hsafe : ∀ j,(panelStart q0 rotation (z j) (u j) (-1) 2).im*
      (panelEnd q0 rotation (z j) (u j) (-1) 2).im<0 →
      crossingReal (panelStart q0 rotation (z j) (u j) (-1) 2)
        (panelEnd q0 rotation (z j) (u j) (-1) 2)≠0)
    (hcount : (∑ j,panelSign q0 rotation (z j) (u j) (-1) 2 : ℤ)=1) : PolynomialCauchy A z u := by
  exact Qatlib.Papers.CrouzeixLS26.MainBound.DoubleLayer.polynomialCauchy_of_support A q0 center normal bound facet z u next hclosed δA δq hδA hδq hA hq0 hnormal hstartFace hendFace rotation hrotation hstart hsafe hcount
end

end QatlibTests.SharpTwoContourRegression
