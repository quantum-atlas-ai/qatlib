/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixContour.ContourCalc.ContourHomotopyIntegral
public import Qatlib.Concepts.MatrixContour.ContourCalc.PolygonResolventPrincipal
public import Qatlib.Papers.CrouzeixLS26.LayerDilation.PolygonGaussWinding
public import Qatlib.Concepts.MatrixContour.ContourCalc.DoubleLayerResidual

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
open Qatlib.Papers.CrouzeixLS26.LayerDilation
open Qatlib.Papers.CrouzeixLS26.LayerDilation.ContourGaussActualTable

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Qatlib.Foundations.PureStateMath Matrix MeasureTheory Set ContinuousLinearMap
open scoped BigOperators Matrix.Norms.L2Operator InnerProduct ENNReal Classical
namespace QatlibTests.FiniteCauchyLayerRegression

noncomputable local instance {I : Type} [Fintype I] [DecidableEq I] : ENormedAddMonoid (Matrix I I ℂ) := NormedAddGroup.toENormedAddMonoid

/-- The identity or estimate `consume_closed_panels_resolvent_homotopy_of_uniform_separation` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_closed_panels_resolvent_homotopy_of_uniform_separation {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (c : ℂ)
    (z₀ u : J → ℂ) (a h : J → ℝ) (next : Equiv.Perm J)
    (hclosed : ∀ j, contourPanel (z₀ j) (u j) (a j) (h j) (a j+h j) =
      contourPanel (z₀ (next j)) (u (next j)) (a (next j)) (h (next j)) (a (next j)))
    (r : ℝ) (hr : 0 < r) (hh : ∀ j, 0 ≤ h j)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j t, t ∈ Icc (a j) (a j+h j) →
      ∀ w ∈ matrixNumericalRange (scalarAnchorHomotopy A c s), r ≤ ‖contourPanel (z₀ j) (u j) (a j) (h j) t-w‖) :
    (∑ j, ∫ t in (a j)..(a j+h j),
      u j • matrixResolvent A (contourPanel (z₀ j) (u j) (a j) (h j) t)) =
    ∑ j, ∫ t in (a j)..(a j+h j),
      u j • matrixResolvent (c • (1 : Matrix I I ℂ))
        (contourPanel (z₀ j) (u j) (a j) (h j) t) := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.closed_panels_resolvent_homotopy_of_uniform_separation A c z₀ u a h next hclosed r hr hh hsep

/-- The identity or estimate `consume_closed_panels_polynomial_normalized_of_uniform_separation` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_closed_panels_polynomial_normalized_of_uniform_separation {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (p : Polynomial ℂ) (c : ℂ)
    (z₀ u : J → ℂ) (a h : J → ℝ) (next : Equiv.Perm J)
    (hclosed : ∀ j, contourPanel (z₀ j) (u j) (a j) (h j) (a j+h j) =
      contourPanel (z₀ (next j)) (u (next j)) (a (next j)) (h (next j)) (a (next j)))
    (r : ℝ) (hr : 0 < r) (hh : ∀ j, 0 ≤ h j)
    (hsep : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j t, t ∈ Set.Icc (a j) (a j+h j) →
      ∀ w ∈ matrixNumericalRange (scalarAnchorHomotopy A c s), r ≤ ‖contourPanel (z₀ j) (u j) (a j) (h j) t-w‖)
    (havoid : ∀ j t, t ∈ Set.Icc (a j) (a j+h j) → contourPanel (z₀ j) (u j) (a j) (h j) t ≠ c)
    (κ : ℂ) (hκ : κ ≠ 0) (hwinding : panelScalarWinding c z₀ u a h = κ) :
    (∑ j, (u j/κ) • (∫ t in (a j)..(a j+h j),
      p.eval (contourPanel (z₀ j) (u j) (a j) (h j) t) •
        matrixResolvent A (contourPanel (z₀ j) (u j) (a j) (h j) t))) =
      Polynomial.aeval A p := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.closed_panels_polynomial_normalized_of_uniform_separation A p c z₀ u a h next hclosed r hr hh hsep havoid κ hκ hwinding

/-- The identity or estimate `consume_panelScalarWinding_eq_crossing_sum` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_panelScalarWinding_eq_crossing_sum {J : Type} [Fintype J] [DecidableEq J]
    (c rotation : ℂ) (z₀ u : J → ℂ) (a h : J → ℝ) (next : Equiv.Perm J)
    (hclosed : ∀ j, contourPanel (z₀ j) (u j) (a j) (h j) (a j+h j) =
      contourPanel (z₀ (next j)) (u (next j)) (a (next j)) (h (next j)) (a (next j)))
    (hr : rotation ≠ 0)
    (hstart : ∀ j, (panelStart c rotation (z₀ j) (u j) (a j) (h j)).im ≠ 0)
    (hsafe : ∀ j, (panelStart c rotation (z₀ j) (u j) (a j) (h j)).im*
        (panelEnd c rotation (z₀ j) (u j) (a j) (h j)).im < 0 →
      crossingReal (panelStart c rotation (z₀ j) (u j) (a j) (h j))
        (panelEnd c rotation (z₀ j) (u j) (a j) (h j)) ≠ 0) :
    panelScalarWinding c z₀ u a h = (2*(Real.pi : ℂ)*Complex.I)*
      ((∑ j, panelSign c rotation (z₀ j) (u j) (a j) (h j) : ℤ) : ℂ) := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.PolygonWinding.panelScalarWinding_eq_crossing_sum c rotation z₀ u a h next hclosed hr hstart hsafe

/-- The identity or estimate `consume_actual_polygon_gauss_of_crossings` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_actual_polygon_gauss_of_crossings
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (p : Polynomial ℂ) (c : ℂ) (hc : c ∈ matrixNumericalRange A)
    (z₀ u : J → ℂ) (a h : J → ℝ) (next : Equiv.Perm J)
    (hclosed : ∀ j, contourPanel (z₀ j) (u j) (a j) (h j) (a j+h j) =
      contourPanel (z₀ (next j)) (u (next j)) (a (next j)) (h (next j)) (a (next j)))
    (r M : ℝ) (d m Q : ℕ) (hr : 0 < r) (hh : ∀ j, 0 < h j)
    (hsmall : ∀ j, h j ≤ r/4) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hp : p.natDegree ≤ d) (hM : 0 ≤ M) (hQ : 1 ≤ Q) (hdegree : d+m ≤ 2*Q-1)
    (hsep : ∀ j t, t ∈ Icc (a j) (a j+h j) →
      ∀ w ∈ matrixNumericalRange A, r ≤ ‖contourPanel (z₀ j) (u j) (a j) (h j) t-w‖)
    (hpbound : ∀ j t, t ∈ Icc (a j) (a j+h j) →
      ‖p.eval (contourPanel (z₀ j) (u j) (a j) (h j) t)‖ ≤ M)
    (rotation : ℂ) (hrotation : rotation ≠ 0)
    (hstart : ∀ j, (panelStart c rotation (z₀ j) (u j) (a j) (h j)).im ≠ 0)
    (hsafe : ∀ j, (panelStart c rotation (z₀ j) (u j) (a j) (h j)).im*
        (panelEnd c rotation (z₀ j) (u j) (a j) (h j)).im < 0 →
      crossingReal (panelStart c rotation (z₀ j) (u j) (a j) (h j))
        (panelEnd c rotation (z₀ j) (u j) (a j) (h j)) ≠ 0)
    (hcount : (∑ j, panelSign c rotation (z₀ j) (u j) (a j) (h j) : ℤ) = 1) :
    ∃ node weight : J → Fin Q → ℝ,
      (∀ j q, node j q ∈ Icc (a j) (a j+h j)) ∧
      (∀ j q, 0 < weight j q) ∧ (∀ j, ∑ q, weight j q = h j) ∧
      ‖(∑ j, ∑ q, (((u j/(2*(Real.pi : ℂ)*Complex.I)) * (weight j q : ℂ)) *
          p.eval (contourPanel (z₀ j) (u j) (a j) (h j) (node j q))) •
            matrixResolvent A (contourPanel (z₀ j) (u j) (a j) (h j) (node j q))) -
        Polynomial.aeval A p‖ ≤
      ∑ j, ‖u j/(2*(Real.pi : ℂ)*Complex.I)‖*(2*h j*(M*r⁻¹*(1/8 : ℝ)^(m+1))) := by
  exact Qatlib.Papers.CrouzeixLS26.LayerDilation.actual_polygon_gauss_of_crossings A p c hc z₀ u a h next hclosed r M d m Q hr hh hsmall hu hp hM hQ hdegree hsep hpbound rotation hrotation hstart hsafe hcount

/-- The identity or estimate `consume_density_split` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_density_split {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (R : J → C(PanelTime,Matrix I I ℂ)) (u : J → ℂ)
    (f : J → C(PanelTime,ℂ)) (n : ℕ) :
    (∑ j,∫ t : PanelTime,(star (f j t))^n • matrixPanelDensity (R j t) (u j))=
      (((4*Real.pi)⁻¹ : ℝ) : ℂ) •
        ((∑ j,∫ t : PanelTime,(star (f j t))^n • velocityTerm (R j t) (u j))+
          star (∑ j,∫ t : PanelTime,(f j t)^n • velocityTerm (R j t) (u j))) := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.DoubleLayer.density_split R u f n

/-- The identity or estimate `consume_cauchy_error_identity` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_cauchy_error_identity {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (R : J → C(PanelTime,Matrix I I ℂ)) (u : J → ℂ)
    (f : J → C(PanelTime,ℂ)) (n : ℕ) (T : Matrix I I ℂ)
    (hC : (∑ j,∫ t : PanelTime,u j • ((f j t)^n • R j t))=
      (2*(Real.pi : ℂ)*Complex.I) • T^n) :
    (2 : ℝ) • (∑ j,∫ t : PanelTime,(star (f j t))^n • matrixPanelDensity (R j t) (u j))-
        (star T)^n=
      (((2*Real.pi)⁻¹ : ℝ) : ℂ) •
        (∑ j,∫ t : PanelTime,(star (f j t))^n • velocityTerm (R j t) (u j)) := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.DoubleLayer.cauchy_error_identity R u f n T hC

/-- The identity or estimate `consume_actual_polygon_dilation` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_actual_polygon_dilation {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (A : Matrix I I ℂ) (z v : J → ℂ) (r : ℝ) (hr : 0<r)
    (hsep : ∀ (j : J) (t : PanelTime),∀ w∈matrixNumericalRange A,
      r≤‖contourPanel (z j) (v j) (-1) 2 (t : ℝ)-w‖)
    (hsupport : ∀ j w,w∈matrixNumericalRange A → 0≤(star (-Complex.I*v j)*(z j-w)).re)
    (hMass : (∑ j,∫ t in (-1 : ℝ)..1,
      matrixPanelDensity (matrixResolvent A (contourPanel (z j) (v j) (-1) 2 t)) (v j))=1)
    (f : J → C(PanelTime,ℂ)) (hf : ∀ j t,‖f j t‖≤1) :
    ∃ (N : ℕ) (w : C(Fin N × PanelTime,(EuclideanSpace ℂ I))) (g : C(Fin N × PanelTime,ℂ)),
      (∀ x,‖analysis (dilationMeasure N) w x‖=‖x‖) ∧
      ‖dilationContraction (dilationMeasure N) g‖≤1 ∧
      ∀ n : ℕ,(analysis (dilationMeasure N) w)† ∘L
        (((dilationContraction (dilationMeasure N) g)†)^n) ∘L analysis (dilationMeasure N) w=
        ∑ j,∫ t : PanelTime,(f j t)^n • panelDensity (canonicalR A z v r hr hsep j t) (v j) := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.DoubleLayer.L2.actual_polygon_dilation A z v r hr hsep hsupport hMass f hf

/-- The identity or estimate `consume_errorMatrix_bound` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_errorMatrix_bound {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (R : J → C(PanelTime,Matrix I I ℂ)) (u : J → ℂ)
    (f : J → C(PanelTime,ℂ)) (r : ℝ)
    (hR : ∀ j t,‖R j t‖≤r⁻¹) (hf : ∀ j t,‖f j t‖≤1) (n : ℕ) :
    ‖errorMatrix R u f n‖≤(2*Real.pi)⁻¹*(∑ j,2*‖u j‖*r⁻¹) := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.DoubleLayer.errorMatrix_bound R u f r hR hf n

/-- The identity or estimate `consume_matrixCurve_commute_polynomial` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_matrixCurve_commute_polynomial {I J : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (z u : J → ℂ) (r : ℝ) (hr : 0<r)
    (hsep : ∀ (j : J) (t : PanelTime),∀ w∈matrixNumericalRange A,
      r≤‖contourPanel (z j) (u j) (-1) 2 (t : ℝ)-w‖) (q : Polynomial ℂ) (j : J) (t : PanelTime) :
    Commute (matrixCurve A z u r hr hsep j t) (Polynomial.aeval A q) := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.DoubleLayer.matrixCurve_commute_polynomial A z u r hr hsep q j t

/-- The identity or estimate `consume_frame_dilation` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_frame_dilation {X E : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (μ : Measure X) [IsFiniteMeasure μ] (w : C(X,E)) (g : C(X,ℂ))
    (hMass : (∫ t,InnerProductSpace.rankOne ℂ (w t) (w t) ∂μ)=1) (hg : ∀ t,‖g t‖≤1) :
    (∀ x,‖analysis μ w x‖=‖x‖) ∧ ‖dilationContraction μ g‖≤1 ∧
      ∀ n : ℕ,(analysis μ w)† ∘L (((dilationContraction μ g)†)^n) ∘L analysis μ w=
        ∫ t,(g t)^n • InnerProductSpace.rankOne ℂ (w t) (w t) ∂μ := by
  exact Qatlib.Foundations.OpCalculus.ContourCalc.DoubleLayer.L2.frame_dilation μ w g hMass hg

/-- The identity or estimate `consume_actual_resolvent_commute` holds with the displayed separation, geometry and norm hypotheses. -/
theorem consume_actual_resolvent_commute {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (z : ℂ) (r : ℝ) (hr : 0<r)
    (hsep : ∀ w∈matrixNumericalRange A,r≤‖z-w‖) : Commute (matrixResolvent A z) A := by
  exact Qatlib.Concepts.MatrixContour.ContourCalc.DoubleLayer.actual_resolvent_commute A z r hr hsep

end QatlibTests.FiniteCauchyLayerRegression
