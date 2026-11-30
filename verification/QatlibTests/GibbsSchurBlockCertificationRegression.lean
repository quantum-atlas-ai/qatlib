/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GibbsSource.SpectralGeom.SchurBlockCertification

@[expose] public section


set_option warningAsError true
set_option autoImplicit false

/-! Literal consumers and nonorthogonal anisotropic regressions. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.GibbsSource.FormAlgebra
open Qatlib.Concepts.GibbsSource.CkgBounds
open Qatlib.Concepts.GibbsSource.SpectralGeom
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QatlasOpenQuestionTests

private def schurGround : Operator 2 := matUnit 0 0 1

private def schurProjection : Operator 2 →ₗ[ℂ] Operator 2 where
  toFun X := ![![0, X 0 1], ![X 1 0, 0]]
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (0 : ℂ) = 0 + 0
      ring
    · change X 0 1 + Y 0 1 = X 0 1 + Y 0 1
      rfl
    · change X 1 0 + Y 1 0 = X 1 0 + Y 1 0
      rfl
    · change (0 : ℂ) = 0 + 0
      ring
  map_smul' c X := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (0 : ℂ) = c * 0
      ring
    · change c * X 0 1 = c * X 0 1
      rfl
    · change c * X 1 0 = c * X 1 0
      rfl
    · change (0 : ℂ) = c * 0
      ring

private def schurParent : Operator 2 →ₗ[ℂ] Operator 2 where
  toFun X := ![![0, X 0 1], ![3*X 1 0+X 1 1, X 1 0+4*X 1 1]]
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (0 : ℂ) = 0 + 0
      ring
    · change X 0 1 + Y 0 1 = X 0 1 + Y 0 1
      rfl
    · change 3 * (X 1 0 + Y 1 0) + (X 1 1 + Y 1 1) =
        (3 * X 1 0 + X 1 1) + (3 * Y 1 0 + Y 1 1)
      ring
    · change (X 1 0 + Y 1 0) + 4 * (X 1 1 + Y 1 1) =
        (X 1 0 + 4 * X 1 1) + (Y 1 0 + 4 * Y 1 1)
      ring
  map_smul' c X := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (0 : ℂ) = c * 0
      ring
    · change c * X 0 1 = c * X 0 1
      rfl
    · change 3 * (c * X 1 0) + c * X 1 1 = c * (3 * X 1 0 + X 1 1)
      ring
    · change c * X 1 0 + 4 * (c * X 1 1) = c * (X 1 0 + 4 * X 1 1)
      ring

private def schurCoordinates : (Fin 2 → ℂ) →ₗ[ℂ] Operator 2 where
  toFun v := ![![0, v 0], ![v 0+v 1, 0]]
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (0 : ℂ) = 0 + 0
      ring
    · change v 0 + w 0 = v 0 + w 0
      rfl
    · change (v 0 + w 0) + (v 1 + w 1) = (v 0 + v 1) + (w 0 + w 1)
      ring
    · change (0 : ℂ) = 0 + 0
      ring
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (0 : ℂ) = c * 0
      ring
    · change c * v 0 = c * v 0
      rfl
    · change c * v 0 + c * v 1 = c * (v 0 + v 1)
      ring
    · change (0 : ℂ) = c * 0
      ring

@[simp] private theorem schurProjection_apply (X : Operator 2) :
    schurProjection X = ![![0, X 0 1], ![X 1 0, 0]] := rfl

@[simp] private theorem schurParent_apply (X : Operator 2) :
    schurParent X = ![![0, X 0 1], ![3*X 1 0+X 1 1, X 1 0+4*X 1 1]] := rfl

@[simp] private theorem schurCoordinates_apply (v : Fin 2 → ℂ) :
    schurCoordinates v = ![![0, v 0], ![v 0+v 1, 0]] := rfl

/-- Schur residual apply for the stated finite source data. -/
private theorem schur_residual_apply (v : Fin 2 → ℂ) :
    schurParent (schurCoordinates v) - schurProjection (schurParent (schurCoordinates v)) =
      (v 0 + v 1) • matUnit 1 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (0 : ℂ) - 0 = (v 0 + v 1) * 0
    ring
  · change v 0 - v 0 = (v 0 + v 1) * 0
    ring
  · change (3 * (v 0 + v 1) + 0) - (3 * (v 0 + v 1) + 0) = (v 0 + v 1) * 0
    ring
  · change ((v 0 + v 1) + 4 * 0) - 0 = (v 0 + v 1) * 1
    ring

/-- Schur inner for the stated finite source data. -/
private theorem schur_inner (X Y : Operator 2) :
    hsInner X Y =
      star (X 0 0)*Y 0 0+star (X 0 1)*Y 0 1+
        star (X 1 0)*Y 1 0+star (X 1 1)*Y 1 1 := by
  simp [hsInner, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Schur parent self Adjoint for the stated finite source data. -/
private theorem schur_parent_selfAdjoint : SourceSelfAdjoint schurParent := by
  intro X Y
  simp only [schur_inner]
  simp [schurParent_apply]
  ring

/-- Schur projection self Adjoint for the stated finite source data. -/
private theorem schur_projection_selfAdjoint : SourceSelfAdjoint schurProjection := by
  intro X Y
  rw [schur_inner, schur_inner]
  change star (0 : ℂ) * Y 0 0 + star (X 0 1) * Y 0 1 +
      star (X 1 0) * Y 1 0 + star (0 : ℂ) * Y 1 1 =
    star (X 0 0) * 0 + star (X 0 1) * Y 0 1 +
      star (X 1 0) * Y 1 0 + star (X 1 1) * 0
  simp

/-- Schur projection idempotent for the stated finite source data. -/
private theorem schur_projection_idempotent (X : Operator 2) :
    schurProjection (schurProjection X)=schurProjection X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Schur ground norm for the stated finite source data. -/
private theorem schur_ground_norm : (hsInner schurGround schurGround).re=1 := by
  norm_num [schur_inner, schurGround, matUnit_apply]

/-- Schur parent ground for the stated finite source data. -/
private theorem schur_parent_ground : schurParent schurGround=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [schurParent_apply, schurGround, matUnit_apply]

/-- Schur projection ground for the stated finite source data. -/
private theorem schur_projection_ground : schurProjection schurGround=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [schurProjection_apply, schurGround, matUnit_apply]

/-- Schur coordinates injective for the stated finite source data. -/
private theorem schur_coordinates_injective : Function.Injective schurCoordinates := by
  intro v w h
  have h0 := congrArg (fun X : Operator 2 => X 0 1) h
  have h1 := congrArg (fun X : Operator 2 => X 1 0) h
  change v 0 = w 0 at h0
  change v 0+v 1 = w 0+w 1 at h1
  funext i
  fin_cases i
  · exact h0
  · rw [h0] at h1
    exact add_left_cancel h1

/-- Schur coordinates range for the stated finite source data. -/
private theorem schur_coordinates_range :
    LinearMap.range schurCoordinates=LinearMap.range schurProjection := by
  ext X
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨schurCoordinates v, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨Y, rfl⟩
    refine ⟨![Y 0 1, Y 1 0-Y 0 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · change Y 0 1 + (Y 1 0 - Y 0 1) = Y 1 0
      ring
    · rfl

/-- Schur trial data for the stated finite source data. -/
private theorem schur_trial_data (v : Fin 2 → ℂ) :
    (hsInner (schurCoordinates v) (schurCoordinates v)).re =
        Complex.normSq (v 0)+Complex.normSq (v 0+v 1) ∧
      (hsInner (schurCoordinates v) (schurParent (schurCoordinates v))).re =
        Complex.normSq (v 0)+3*Complex.normSq (v 0+v 1) ∧
      (hsInner
        (schurParent (schurCoordinates v)-schurProjection (schurParent (schurCoordinates v)))
        (schurParent (schurCoordinates v)-schurProjection (schurParent (schurCoordinates v)))).re =
          Complex.normSq (v 0+v 1) := by
  constructor
  · rw [schur_inner]
    change (star (0 : ℂ) * 0 + star (v 0) * v 0 +
      star (v 0 + v 1) * (v 0 + v 1) + star (0 : ℂ) * 0).re = _
    simp [Complex.normSq, Complex.mul_re]
    ring
  constructor
  · rw [schur_inner]
    change (star (0 : ℂ) * 0 + star (v 0) * v 0 +
      star (v 0 + v 1) * (3 * (v 0 + v 1) + 0) +
      star (0 : ℂ) * ((v 0 + v 1) + 4 * 0)).re = _
    simp [Complex.normSq, Complex.mul_re]
    ring
  · rw [schur_residual_apply, hsInner_smul_left, hsInner_smul_right, hsInner_matUnit_left]
    change (star (v 0 + v 1) * ((v 0 + v 1) * 1)).re = Complex.normSq (v 0 + v 1)
    rw [mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Schur matrix positive for the stated finite source data. -/
private theorem schur_matrix_positive (v : Fin 2 → ℂ) (hv : v≠0) :
    (hsInner
      (schurParent (schurCoordinates v)-schurProjection (schurParent (schurCoordinates v)))
      (schurParent (schurCoordinates v)-schurProjection (schurParent (schurCoordinates v)))).re <
        ((4:ℝ)-9/10)*
          ((hsInner (schurCoordinates v) (schurParent (schurCoordinates v))).re-
            (9/10)*(hsInner (schurCoordinates v) (schurCoordinates v)).re) := by
  obtain ⟨hn, he, hr⟩ := schur_trial_data v
  have hFv : schurCoordinates v≠0 := by
    intro h
    apply hv
    exact schur_coordinates_injective (h.trans (map_zero schurCoordinates).symm)
  have hp := hsInner_self_pos hFv
  rw [hn] at hp
  rw [hn, he, hr]
  have h0 := Complex.normSq_nonneg (v 0)
  have h1 := Complex.normSq_nonneg (v 0+v 1)
  nlinarith only [hp, h0, h1]

/-- Schur ritz upper for the stated finite source data. -/
private theorem schur_ritz_upper (v : Fin 2 → ℂ) :
    (hsInner (schurCoordinates v) (schurParent (schurCoordinates v))).re ≤
      3*(hsInner (schurCoordinates v) (schurCoordinates v)).re := by
  obtain ⟨hn, he, _⟩ := schur_trial_data v
  rw [hn, he]
  nlinarith only [Complex.normSq_nonneg (v 0)]

/-- Schur complement floor for the stated finite source data. -/
private theorem schur_complement_floor (Y : Operator 2) (hPY : schurProjection Y=0)
    (hGY : hsInner schurGround Y=0) :
    4*(hsInner Y Y).re ≤ (hsInner Y (schurParent Y)).re := by
  have h01 : Y 0 1=0 := by
    have h := congrArg (fun X : Operator 2 => X 0 1) hPY
    change Y 0 1 = (0 : ℂ) at h
    exact h
  have h10 : Y 1 0=0 := by
    have h := congrArg (fun X : Operator 2 => X 1 0) hPY
    change Y 1 0 = (0 : ℂ) at h
    exact h
  have h00 : Y 0 0=0 := by
    simpa [schur_inner, schurGround, matUnit_apply] using hGY
  have he : (hsInner Y (schurParent Y)).re = (4 : ℝ) * (hsInner Y Y).re := by
    rw [schur_inner, schur_inner]
    change (star (Y 0 0) * 0 + star (Y 0 1) * Y 0 1 +
        star (Y 1 0) * (3 * Y 1 0 + Y 1 1) +
        star (Y 1 1) * (Y 1 0 + 4 * Y 1 1)).re =
      (4 : ℝ) * (star (Y 0 0) * Y 0 0 + star (Y 0 1) * Y 0 1 +
        star (Y 1 0) * Y 1 0 + star (Y 1 1) * Y 1 1).re
    rw [h00, h01, h10]
    simp [Complex.mul_re]
    ring
  exact le_of_eq he.symm

/-- A complete four-dimensional source map passes the strict matrix criterion
in a genuinely nonorthogonal trial basis and has exactly two low modes. -/
private theorem gssr_anisotropic_nonorthogonal_fixture :
    (∀ X, schurParent X=0 ↔ ∃ c : ℂ, X=c • schurGround) ∧
      FormGapAtLeast (fun X => (hsInner X (schurParent X)).re) schurGround (9/10) ∧
      (9/10:ℝ) < sourcePositiveGap schurParent schur_parent_selfAdjoint ∧
      (sourcePositiveLowModes schurParent schur_parent_selfAdjoint (7/2)).card=2 :=
  source_schurResidual_strict_coordinate_certificate (by norm_num)
    schurParent schurProjection schur_parent_selfAdjoint schur_projection_selfAdjoint
    schur_projection_idempotent schurGround schur_ground_norm schur_parent_ground
    schur_projection_ground schurCoordinates schur_coordinates_injective schur_coordinates_range
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    schur_matrix_positive schur_ritz_upper schur_complement_floor

/-- The coordinate Gram and residual Gram both contain nonzero correlations. -/
private theorem gssr_correlated_coordinate_Grams :
    hsInner (schurCoordinates ![1, 0]) (schurCoordinates ![1, 0])=2 ∧
      hsInner (schurCoordinates ![1, 0]) (schurCoordinates ![0, 1])=1 ∧
      hsInner
        (schurParent (schurCoordinates ![1, 0])-
          schurProjection (schurParent (schurCoordinates ![1, 0])))
        (schurParent (schurCoordinates ![0, 1])-
          schurProjection (schurParent (schurCoordinates ![0, 1])))=1 := by
  constructor
  · rw [schur_inner]
    change star (0 : ℂ) * 0 + star (1 : ℂ) * 1 +
      star (1 + 0 : ℂ) * (1 + 0) + star (0 : ℂ) * 0 = 2
    norm_num
  constructor
  · rw [schur_inner]
    change star (0 : ℂ) * 0 + star (1 : ℂ) * 0 +
      star (1 + 0 : ℂ) * (0 + 1) + star (0 : ℂ) * 0 = 1
    norm_num
  · rw [schur_residual_apply, schur_residual_apply]
    norm_num [hsInner_matUnit_left, matUnit_apply]

/-- Every uniform scalar Ritz/residual summary of this actual block fails
the older budget at the same threshold, while the matrix certificate succeeds. -/
private theorem gssr_uniform_scalar_budget_fails :
    ¬ ∃ θ η : ℝ, (9/10:ℝ) ≤ θ ∧ 0 ≤ η ∧
      η^2 ≤ (θ-9/10)*(4-9/10) ∧
      (∀ v, θ*(hsInner (schurCoordinates v) (schurCoordinates v)).re ≤
        (hsInner (schurCoordinates v) (schurParent (schurCoordinates v))).re) ∧
      (∀ v,
        (hsInner
          (schurParent (schurCoordinates v)-schurProjection (schurParent (schurCoordinates v)))
          (schurParent (schurCoordinates v)-schurProjection (schurParent (schurCoordinates v)))).re ≤
            η^2*(hsInner (schurCoordinates v) (schurCoordinates v)).re) := by
  rintro ⟨θ, η, _, hη, hb, ht, hr⟩
  have hlo := ht ![1, -1]
  have hres := hr ![0, 1]
  obtain ⟨hn0, he0, _⟩ := schur_trial_data ![1, -1]
  obtain ⟨hn1, _, hr1⟩ := schur_trial_data ![0, 1]
  rw [hn0, he0] at hlo
  rw [hn1, hr1] at hres
  norm_num [abs_of_nonneg hη] at hlo hres
  nlinarith only [hb, hlo, hres, sq_nonneg (η-1)]


/-- The sharp interval-certified six-mode parameters are homogeneous in the
physical common factor and yield a strict actual-gap lower bound. -/
theorem gssr_sixMode_parameters {D : ℕ} (hD : 1<D)
    (L P : Operator D →ₗ[ℂ] Operator D)
    (hL : SourceSelfAdjoint L) (hP : SourceSelfAdjoint P)
    (hPP : ∀ X, P (P X)=P X) (G : Operator D)
    (hG : (hsInner G G).re=1) (hLG : L G=0) (hPG : P G=0)
    (F : (Fin 6 → ℂ) →ₗ[ℂ] Operator D)
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    {s : ℝ} (hs : 0<s)
    (hschur : ∀ v, v≠0 →
      (hsInner (L (F v)-P (L (F v))) (L (F v)-P (L (F v)))).re <
        (((51:ℝ)/10)*s-((295355695829807:ℝ)/10^14)*s)*
          ((hsInner (F v) (L (F v))).re-
            (((295355695829807:ℝ)/10^14)*s)*(hsInner (F v) (F v)).re))
    (hritzUpper : ∀ v, (hsInner (F v) (L (F v))).re ≤
      (((39:ℝ)/10)*s)*(hsInner (F v) (F v)).re)
    (hcomp : ∀ Y, P Y=0 → hsInner G Y=0 →
      (((51:ℝ)/10)*s)*(hsInner Y Y).re ≤ (hsInner Y (L Y)).re) :
    (∀ X, L X=0 ↔ ∃ c : ℂ, X=c • G) ∧
      FormGapAtLeast (fun X => (hsInner X (L X)).re) G
        (((295355695829807:ℝ)/10^14)*s) ∧
      ((295355695829807:ℝ)/10^14)*s < sourcePositiveGap L hL ∧
      (sourcePositiveLowModes L hL (4*s)).card=6 := by
  exact source_schurResidual_strict_coordinate_certificate hD L P hL hP hPP G hG hLG hPG
    F hF hspan (by positivity) (by nlinarith only [hs])
    (by nlinarith only [hs]) (by nlinarith only [hs]) hschur hritzUpper hcomp

/-- The closed matrix criterion retains equality at an invariant trial Ritz floor. -/
theorem gssr_zeroResidual_closed_threshold {D r : ℕ} (hD : 1<D)
    (L P : Operator D →ₗ[ℂ] Operator D)
    (hL : SourceSelfAdjoint L) (hP : SourceSelfAdjoint P)
    (hPP : ∀ X, P (P X)=P X) (G : Operator D)
    (hG : (hsInner G G).re=1) (hLG : L G=0) (hPG : P G=0)
    (F : (Fin r → ℂ) →ₗ[ℂ] Operator D)
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    {γ lam μ t : ℝ} (hγ : 0<γ) (hγμ : γ<μ) (hlt : lam<t) (htμ : t<μ)
    (hinvariant : ∀ v, L (F v)=P (L (F v)))
    (hritzLower : ∀ v, γ*(hsInner (F v) (F v)).re ≤ (hsInner (F v) (L (F v))).re)
    (hritzUpper : ∀ v, (hsInner (F v) (L (F v))).re ≤ lam*(hsInner (F v) (F v)).re)
    (hcomp : ∀ Y, P Y=0 → hsInner G Y=0 →
      μ*(hsInner Y Y).re ≤ (hsInner Y (L Y)).re) :
    γ ≤ sourcePositiveGap L hL ∧ (sourcePositiveLowModes L hL t).card=r := by
  have hs (v : Fin r → ℂ) :
      (hsInner (L (F v)-P (L (F v))) (L (F v)-P (L (F v)))).re ≤
        (μ-γ)*((hsInner (F v) (L (F v))).re-γ*(hsInner (F v) (F v)).re) := by
    have hz : L (F v)-P (L (F v))=0 := sub_eq_zero.mpr (hinvariant v)
    rw [hz]
    simpa [hsInner] using
      mul_nonneg (sub_pos.mpr hγμ).le (sub_nonneg.mpr (hritzLower v))
  exact (source_schurResidual_coordinate_certificate hD L P hL hP hPP G hG hLG hPG
    F hF hspan hγ hγμ hlt htμ hs hritzUpper hcomp).2.2



end QatlasOpenQuestionTests
