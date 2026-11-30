/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSubspaceProjectionTransport

@[expose] public section


set_option warningAsError true
set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.GibbsSource.FormAlgebra
open Qatlib.Concepts.GibbsSource.CkgBounds
open Qatlib.Concepts.GibbsSource.SpectralGeom
open Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport
open scoped BigOperators MatrixOrder ComplexOrder

/-! Literal consumers of the exact equal-rank projector comparison.
The true spectral basis is explicit and cannot be replaced by the trial basis. -/

/-- Same finite coordinate domain expresses equal rank without assuming a
reverse angle bound. -/
example (U V : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 10))
    (hU : ∀ z, ‖U z‖=‖z‖) (hV : ∀ z, ‖V z‖=‖z‖) :
    ‖trialProjection U-trialProjection V‖ =
      ‖((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 10)))-
        trialProjection V).comp U‖ :=
  norm_trialProjection_sub_eq_directed U V hU hV

/-- The closed boundary at angle norm one is included. -/
example (U V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 4))
    (hU : ∀ z, ‖U z‖=‖z‖) (hV : ∀ z, ‖V z‖=‖z‖)
    (hboundary : ‖((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 4)))-
      trialProjection V).comp U‖=1) :
    ‖trialProjection U-trialProjection V‖=1 :=
  (norm_trialProjection_sub_eq_directed U V hU hV).trans hboundary

/-- Equal rank is essential: a zero trial projector has zero directed defect
toward the full space although their projector distance is one. -/
example :
    ‖(0 : ℂ →L[ℂ] ℂ)-ContinuousLinearMap.id ℂ ℂ‖=1 ∧
      ‖((ContinuousLinearMap.id ℂ ℂ)-ContinuousLinearMap.id ℂ ℂ).comp
        (0 : ℂ →L[ℂ] ℂ)‖=0 := by
  norm_num

/-- Complex phases are admitted without replacing the complex space by its
real or self-adjoint part. -/
example :
    let U : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let V : ℂ →L[ℂ] ℂ := Complex.I • ContinuousLinearMap.id ℂ ℂ
    ‖trialProjection U-trialProjection V‖ =
      ‖((ContinuousLinearMap.id ℂ ℂ)-trialProjection V).comp U‖ := by
  dsimp only
  exact norm_trialProjection_sub_eq_directed _ _ (fun z => rfl)
    (fun z => by simp)

/-- The abstract source theorem consumes the actual full matrix source,
its unique kernel, spectral cut, and an exact basis representation separately. -/
example (L : Operator 3 →ₗ[ℂ] Operator 3) (hL : SourceSelfAdjoint L)
    (hpos : ∀ X, 0 ≤ (hsInner X (L X)).re) (G : Operator 3)
    (hker : ∀ X, L X=0 → ∃ c : ℂ, X=c • G)
    (U V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3))
    (hU : ∀ z, ‖U z‖=‖z‖) (hV : ∀ z, ‖V z‖=‖z‖)
    (hVrange : trialProjection V=sourceMap (sourcePositiveLowProjection L hL 4))
    (hsep : ∀ i, 0<sourceEigenvalues L hL i → 4<sourceEigenvalues L hL i →
      5≤sourceEigenvalues L hL i)
    (hcenter : ∀ z, inner ℂ (sourceEuclideanVector G) (U z)=0)
    (hcap : ∀ z, (inner ℂ z (trialCompression (sourceMap L) U z)).re ≤ 3*‖z‖^2)
    (hres : ‖trialResidual (sourceMap L) U‖ ≤ (1:ℝ)/1000) :
    ‖trialProjection U-sourceMap (sourcePositiveLowProjection L hL 4)‖ ≤ (1:ℝ)/2000 := by
  have h := source_low_trialProjection_sub_norm_le L hL hpos G hker U V hU hV
    (by norm_num : (4:ℝ)<5) (by norm_num : (3:ℝ)<5) hVrange hsep hcenter hcap hres
  norm_num at h ⊢
  exact h
