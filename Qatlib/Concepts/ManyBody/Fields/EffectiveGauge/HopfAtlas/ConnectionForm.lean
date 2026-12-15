/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.Gauge
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# Connection covectors and divergence in physical coordinates

The connection pairs the full real Fréchet derivative on Euclidean three-space with the
vertical Hopf direction. The operator norm estimates compare actual first jets. The trace
identity uses the actual derivative of the velocity, under differentiability at the point.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion RealInnerProductSpace

namespace Qatlib.Concepts.EffectiveGauge.HopfAtlas

open Qatlib.Concepts.EffectiveGauge.HopfAtlas

/-- The real connection covector of a quaternion field at a spatial point. -/
def connectionForm (q : QuaternionField) (x : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
  (innerSL ℝ (iAxis * q x)).comp (fderiv ℝ q x)

/-- Evaluating the connection form on a coordinate unit vector recovers the physical component. -/
@[simp] theorem connectionForm_single (q : QuaternionField) (x : SpatialPoint) (j : Fin 3) :
    connectionForm q x (EuclideanSpace.single j 1) = connection q x j := rfl

/-- The difference of two connection forms is controlled by the value and derivative errors
in the Euclidean and operator norms. The constants are independent of direction. -/
theorem norm_connectionForm_sub_le (q r : QuaternionField) (x : SpatialPoint) :
    ‖connectionForm q x - connectionForm r x‖ ≤
      ‖q x‖ * ‖fderiv ℝ q x - fderiv ℝ r x‖ + ‖q x - r x‖ * ‖fderiv ℝ r x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hq :
      ‖inner ℝ (iAxis * q x) ((fderiv ℝ q x - fderiv ℝ r x) v)‖ ≤
        (‖q x‖ * ‖fderiv ℝ q x - fderiv ℝ r x‖) * ‖v‖ := by
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    rw [norm_mul, norm_iAxis, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  have hr :
      ‖inner ℝ (iAxis * (q x - r x)) (fderiv ℝ r x v)‖ ≤
        (‖q x - r x‖ * ‖fderiv ℝ r x‖) * ‖v‖ := by
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    rw [norm_mul, norm_iAxis, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  have heq :
      (connectionForm q x - connectionForm r x) v =
        inner ℝ (iAxis * q x) ((fderiv ℝ q x - fderiv ℝ r x) v) +
        inner ℝ (iAxis * (q x - r x)) (fderiv ℝ r x v) := by
    change inner ℝ (iAxis * q x) (fderiv ℝ q x v) -
      inner ℝ (iAxis * r x) (fderiv ℝ r x v) = _
    rw [sub_apply, inner_sub_right, mul_sub, inner_sub_left]
    ring
  rw [heq, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hq hr)

/-- Smoothly varying a left phase adds its full real differential, weighted by the squared
norm of the original field. For a unit field the weight is one. -/
theorem connectionForm_left_phase {q : QuaternionField} {θ : SpatialPoint → ℝ} {x : SpatialPoint}
    (hq : DifferentiableAt ℝ q x) (hθ : DifferentiableAt ℝ θ x) :
    connectionForm (fun y => phase (θ y) * q y) x =
      connectionForm q x + Quaternion.normSq (q x) • fderiv ℝ θ x := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro j
  change connectionForm (fun y => phase (θ y) * q y) x (EuclideanSpace.basisFun (Fin 3) ℝ j) =
    (connectionForm q x + Quaternion.normSq (q x) • fderiv ℝ θ x)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)
  simp only [EuclideanSpace.basisFun_apply, add_apply, smul_apply,
    smul_eq_mul, connectionForm_single]
  rw [connection_gauge hq hθ, mul_comm (Quaternion.normSq (q x))]

/-- Divergence in the physical coordinates is the linear trace of the actual spatial derivative. -/
theorem divergence_eq_trace_fderiv {u : SpatialPoint → SpatialPoint} {x : SpatialPoint}
    (hu : DifferentiableAt ℝ u x) :
    divergence u x = LinearMap.trace ℝ SpatialPoint (fderiv ℝ u x).toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  unfold divergence Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro j _
  let p := EuclideanSpace.proj (𝕜 := ℝ) j
  have hd := p.hasFDerivAt.comp x hu.hasFDerivAt
  rw [show (fun y => u y j) = p ∘ u from rfl, hd.fderiv]
  simp [p, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply]

/-- The absolute divergence is at most three times the operator norm of the physical
velocity derivative. The constant is the dimension of the Euclidean domain. -/
theorem abs_divergence_le {u : SpatialPoint → SpatialPoint} {x : SpatialPoint}
    (hu : DifferentiableAt ℝ u x) :
    |divergence u x| ≤ 3 * ‖fderiv ℝ u x‖ := by
  rw [divergence_eq_trace_fderiv hu,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
  let D := fderiv ℝ u x
  change |∑ j : Fin 3, D (EuclideanSpace.basisFun (Fin 3) ℝ j) j| ≤ _
  calc
    _ ≤ ∑ j : Fin 3, |D (EuclideanSpace.basisFun (Fin 3) ℝ j) j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, ‖D‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (PiLp.norm_apply_le (D (EuclideanSpace.basisFun (Fin 3) ℝ j)) j).trans
        (by simpa using D.le_opNorm (EuclideanSpace.basisFun (Fin 3) ℝ j))
    _ = _ := by simp [D]

end Qatlib.Concepts.EffectiveGauge.HopfAtlas
