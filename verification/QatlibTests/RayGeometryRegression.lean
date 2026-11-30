/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.PureStateMath.RayDistance.UnitaryAngle
import Qatlib.Papers.ProjectorQAOA26.StageStability.OpNormBridge
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-dimensional ray geometry

The witnesses exercise a nonreal phase, an orthogonal pair, a nontrivial overlap,
and the Fisher normalization along a differentiable unit-state rotation.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.RayDistance
open PhaseGeometry ProjectorGeometry UnitaryAngle
open Qatlib.Papers.ProjectorQAOA26.StageStability
  (phaseDist phaseDist_nonneg phaseDist_sq l2inner_eq_dotProduct l2abs norm_ofLp)

/-- The finite complex Euclidean space of one qubit. -/
private abbrev Qubit := EuclideanSpace ℂ (Fin 2)

/-- The first standard basis ket. -/
private noncomputable def e₀ : Qubit := EuclideanSpace.single 0 1

/-- The second standard basis ket. -/
private noncomputable def e₁ : Qubit := EuclideanSpace.single 1 1

/-- A normalized ket with unequal, strictly positive amplitudes. -/
private noncomputable def tilted : Qubit := WithLp.toLp 2 ![3 / 5, 4 / 5]

/-- The first standard basis ket is normalized. -/
private theorem norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

/-- The second standard basis ket is normalized. -/
private theorem norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

/-- The tilted ket has unit Euclidean norm. -/
private theorem norm_tilted : ‖tilted‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [tilted, norm_div]

/-- The tilted ket has a strictly interior overlap with the first basis ket. -/
private theorem inner_e₀_tilted : ⟪e₀, tilted⟫_ℂ = 3 / 5 := by
  simp [e₀, tilted, EuclideanSpace.inner_single_left]

/-- The tilted ket has a nonzero component on the second basis ket. -/
private theorem inner_tilted_e₁ : ⟪tilted, e₁⟫_ℂ = 4 / 5 := by
  simp [tilted, e₁, EuclideanSpace.inner_single_right, Complex.conj_ofNat]

example : aligningPhase e₀ (Complex.I • tilted) = -Complex.I := by
  rw [aligningPhase, inner_smul_right, inner_e₀_tilted, norm_mul, Complex.norm_I, one_mul]
  norm_num [map_mul, norm_div, Complex.I_ne_zero, Complex.conj_ofNat]
  ring

example : rayDistance e₀ (Complex.I • e₀) = 0 := by
  apply (ray_distance_eq_zero_iff _ _).mpr
  refine ⟨-Complex.I, by simp, ?_⟩
  rw [smul_smul]
  simp

example : aligningPhase e₀ e₁ = 1 := by
  simp [aligningPhase, e₀, e₁, EuclideanSpace.inner_single_left]

/-- The tilted ray has strictly positive chordal distance from the first basis state. -/
private theorem ray_distance_sq_tilted : rayDistance e₀ tilted ^ 2 = 4 / 5 := by
  rw [ray_distance_sq_of_unit norm_e₀ norm_tilted, inner_e₀_tilted]
  norm_num [norm_div]

example (z : ℂ) (hz : ‖z‖ = 1) : (4 / 5 : ℝ) ≤ ‖e₀ - z • tilted‖ ^ 2 := by
  rw [← ray_distance_sq_tilted]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (ray_distance_le e₀ tilted hz)

example : rayDistance e₀ e₁ ≤ rayDistance e₀ tilted + rayDistance tilted e₁ :=
  ray_distance_triangle e₀ tilted e₁

example :
    ‖Matrix.vecMulVec (WithLp.ofLp e₀) (star (WithLp.ofLp e₀)) -
      Matrix.vecMulVec (WithLp.ofLp tilted) (star (WithLp.ofLp tilted))‖ = 4 / 5 := by
  rw [matrix_norm_vec_mul_vec_sub norm_e₀ norm_tilted, inner_e₀_tilted]
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 / 5 by norm_num)]
  congr 1
  norm_num [norm_div]

example :
    rayDistance e₀ tilted =
      Qatlib.Papers.ProjectorQAOA26.StageStability.phaseDist (WithLp.ofLp e₀) (WithLp.ofLp tilted) := by
  have h : l2abs (WithLp.ofLp e₀) (WithLp.ofLp tilted) = ‖⟪e₀, tilted⟫_ℂ‖ := by
    rw [l2abs, l2inner_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm (WithLp.ofLp tilted) (star (WithLp.ofLp e₀)), Complex.norm_def]
  apply (sq_eq_sq₀ (norm_nonneg _) (phaseDist_nonneg _ _)).mp
  change rayDistance e₀ tilted ^ 2 = phaseDist (WithLp.ofLp e₀) (WithLp.ofLp tilted) ^ 2
  rw [ray_distance_sq, phaseDist_sq, norm_ofLp e₀, norm_ofLp tilted, h]
  ring

/-- A real rotation of the two standard basis kets. -/
private noncomputable def rotation (t : ℝ) : Qubit :=
  Real.cos t • e₀ + Real.sin t • e₁

/-- The rotation passes through the first basis ket at zero. -/
private theorem rotation_zero : rotation 0 = e₀ := by simp [rotation]

/-- The rotation has nonzero velocity along the second basis ket at zero. -/
private theorem rotation_deriv : HasDerivAt rotation e₁ 0 := by
  change HasDerivAt ((fun t : ℝ => Real.cos t • e₀) + (fun t : ℝ => Real.sin t • e₁)) e₁ 0
  simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] using
    ((Real.hasDerivAt_cos 0).smul_const e₀).add ((Real.hasDerivAt_sin 0).smul_const e₁)

/-- The overlap of the tilted reference with the rotating state starts at three fifths. -/
private theorem rotation_overlap : ‖⟪tilted, rotation 0⟫_ℂ‖ = 3 / 5 := by
  rw [rotation_zero, norm_inner_symm (𝕜 := ℂ) tilted e₀, inner_e₀_tilted]
  norm_num [norm_div]

/-- The rotation moves toward the tilted ray with unit Wootters angular speed. -/
private theorem rotation_angle_deriv :
    deriv (fun t => woottersAngle tilted (rotation t)) 0 = -1 := by
  have he : ⟪tilted, e₀⟫_ℂ = conj (3 / 5) := by
    rw [← inner_conj_symm tilted e₀, inner_e₀_tilted]
  rw [(has_deriv_at_wootters_angle tilted rotation_deriv (by rw [rotation_overlap]; norm_num)
    (by rw [rotation_overlap]; norm_num)).deriv, rotation_overlap, rotation_zero,
    he, starRingEnd_self_apply, inner_tilted_e₁]
  have h : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 / 5 by norm_num)]
    congr 1
    norm_num
  rw [h]
  norm_num [Complex.mul_re, Complex.div_re, Complex.div_im]

example :
    binaryFisherInformation (‖⟪tilted, rotation 0⟫_ℂ‖ ^ 2)
      (deriv (fun t => ‖⟪tilted, rotation t⟫_ℂ‖ ^ 2) 0) = 4 := by
  rw [binary_fisher_eq_four_angular_speed_sq tilted rotation_deriv
    (by rw [rotation_overlap]; norm_num) (by rw [rotation_overlap]; norm_num), rotation_angle_deriv]
  norm_num

/-- A Hamiltonian with energy zero on the first basis ket and energy one on the second. -/
private noncomputable def generator : Qubit →L[ℂ] Qubit :=
  InnerProductSpace.rankOne ℂ e₁ e₁

/-- The Hamiltonian is an orthogonal projector. -/
private theorem generator_projection : IsStarProjection generator :=
  InnerProductSpace.isStarProjection_rankOne_self norm_e₁

/-- The pure-state Fisher information is strictly positive for the tilted state under
this generator. -/
private theorem tilted_fisher :
    pureFisherInformation tilted (-Complex.I • generator tilted) = 576 / 625 := by
  have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    generator_projection.isSelfAdjoint
  have hinner : ⟪tilted, generator tilted⟫_ℂ = (16 / 25 : ℂ) := by
    have he : ⟪e₁, tilted⟫_ℂ = conj (4 / 5) := by
      rw [← inner_conj_symm e₁ tilted, inner_tilted_e₁]
    rw [generator, InnerProductSpace.rankOne_apply, inner_smul_right, he, inner_tilted_e₁]
    norm_num [Complex.conj_ofNat]
  have hidem : generator (generator tilted) = generator tilted :=
    congrArg (fun T : Qubit →L[ℂ] Qubit => T tilted) generator_projection.isIdempotentElem.eq
  rw [pure_fisher_eq_four_energy_variance generator hsymm, energy_variance_eq generator hsymm
    norm_tilted, hidem, energyExpectation, hinner]
  norm_num [Complex.div_re, Complex.div_im]

example (t : ℝ) : ‖schrodingerEvolution generator tilted t‖ = 1 :=
  (norm_schrodinger_evolution generator generator_projection.isSelfAdjoint tilted t).trans norm_tilted

#print axioms PhaseGeometry.is_least_ray_distance
#print axioms PhaseGeometry.ray_distance_triangle
#print axioms ProjectorGeometry.matrix_norm_vec_mul_vec_sub
#print axioms UnitaryAngle.binary_fisher_le_four_energy_variance
#print axioms UnitaryAngle.has_deriv_at_schrodinger_evolution
