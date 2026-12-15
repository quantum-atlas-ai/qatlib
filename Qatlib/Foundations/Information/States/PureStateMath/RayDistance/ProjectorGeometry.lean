/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.RayDistance.PhaseGeometry
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Operator distance of pure-state projectors

The difference of two unit-vector projectors satisfies a cubic identity.
Self-adjointness then determines its operator norm, with the coincident-ray case
included. The coordinate version uses the matrix norm induced by the Euclidean vector norm.
-/

@[expose] public section

namespace Qatlib.Foundations.PureStateMath.RayDistance.ProjectorGeometry

open scoped InnerProductSpace ComplexConjugate Matrix Matrix.Norms.L2Operator
open InnerProductSpace
open Qatlib.Foundations.PureStateMath.RayDistance.PhaseGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Squared overlap as a complex scalar, in the order induced by composition of projectors. -/
private theorem inner_mul_reverse (u v : E) :
    ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ = (↑(‖⟪u, v⟫_ℂ‖ ^ 2) : ℂ) := by
  rw [← inner_conj_symm v u, Complex.mul_conj, Complex.sq_norm]

section OperatorNorm

variable [CompleteSpace E]

/-- The projector difference has operator norm equal to the sine of the Wootters angle,
expressed as the square root of the squared-overlap deficit. -/
theorem norm_rank_one_sub {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖rankOne ℂ u u - rankOne ℂ v v‖ = Real.sqrt (1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
  let P := rankOne ℂ u u
  let Q := rankOne ℂ v v
  let A := P - Q
  let c : ℝ := ‖⟪u, v⟫_ℂ‖ ^ 2
  have hbound := norm_inner_le_norm (𝕜 := ℂ) u v
  rw [hu, hv, mul_one] at hbound
  have hc : c ≤ 1 := by
    dsimp [c]
    nlinarith [norm_nonneg ⟪u, v⟫_ℂ]
  have hP : P * P = P := isIdempotentElem_rankOne_self hu
  have hQ : Q * Q = Q := isIdempotentElem_rankOne_self hv
  have hPQ : P * Q * P = (c : ℂ) • P := by
    ext x
    change P (Q (P x)) = (c : ℂ) • P x
    simp only [P, Q, rankOne_apply, inner_smul_right, smul_smul]
    rw [mul_assoc, inner_mul_reverse v u, norm_inner_symm (𝕜 := ℂ) v u, mul_comm]
  have hQP : Q * P * Q = (c : ℂ) • Q := by
    ext x
    change Q (P (Q x)) = (c : ℂ) • Q x
    simp only [P, Q, rankOne_apply, inner_smul_right, smul_smul]
    rw [mul_assoc, inner_mul_reverse u v, mul_comm]
  have hPQQ : P * Q * Q = P * Q := by rw [mul_assoc, hQ]
  have hQPP : Q * P * P = Q * P := by rw [mul_assoc, hP]
  have hcube : A * A * A = ((1 - c : ℝ) : ℂ) • A := by
    calc
      A * A * A = P * P * P - P * P * Q - P * Q * P + P * Q * Q -
          Q * P * P + Q * P * Q + Q * Q * P - Q * Q * Q := by
        dsimp [A]
        noncomm_ring
      _ = _ := by
        simp only [hP, hQ, hPQQ, hQPP, hPQ, hQP, Complex.ofReal_sub, Complex.ofReal_one]
        dsimp [A]
        module
  have hA : IsSelfAdjoint A :=
    (isStarProjection_rankOne_self hu).isSelfAdjoint.sub
      (isStarProjection_rankOne_self hv).isSelfAdjoint
  have hAA : IsSelfAdjoint (A * A) := by
    rw [← pow_two]
    exact hA.pow 2
  change ‖A‖ = Real.sqrt (1 - c)
  by_cases hzero : A = 0
  · have he : P = Q := sub_eq_zero.mp hzero
    have hu' : P u = u := by simp [P, hu]
    have hc' : ‖⟪v, u⟫_ℂ‖ = 1 := by
      have h := congrArg norm (congrArg (fun T : E →L[ℂ] E => T u) he)
      simpa only [hu', Q, rankOne_apply, norm_smul, hv, mul_one, hu] using h.symm
    simp [hzero, c, norm_inner_symm (𝕜 := ℂ) u v, hc']
  · have hfour : (A * A) * (A * A) = ((1 - c : ℝ) : ℂ) • (A * A) := by
      rw [← mul_assoc, hcube, smul_mul_assoc]
    have hn := congrArg norm hfour
    rw [hAA.norm_mul_self, norm_smul, hA.norm_mul_self, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hc)] at hn
    have hs : ‖A‖ ^ 2 = 1 - c := by
      have hp : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hzero)
      exact mul_right_cancel₀ hp (by simpa only [pow_two] using hn)
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]

/-- The operator distance of two pure-state projectors is bounded by their chordal ray distance. -/
theorem norm_rank_one_sub_le_ray_distance {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖rankOne ℂ u u - rankOne ℂ v v‖ ≤ rayDistance u v := by
  rw [norm_rank_one_sub hu hv]
  calc
    _ ≤ Real.sqrt (rayDistance u v ^ 2) := by
      rw [ray_distance_sq_of_unit hu hv]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (1 - ‖⟪u, v⟫_ℂ‖)]
    _ = _ := Real.sqrt_sq (norm_nonneg _)

/-- The projector distance is the sine of the undoubled Wootters angle. -/
theorem norm_rank_one_sub_eq_sin_angle {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖rankOne ℂ u u - rankOne ℂ v v‖ = Real.sin (woottersAngle u v) := by
  rw [norm_rank_one_sub hu hv, woottersAngle, Real.sin_arccos]

end OperatorNorm

/-- A unit phase leaves the rank-one operator unchanged. -/
theorem rank_one_phase_invariant (v : E) {z : ℂ} (hz : ‖z‖ = 1) :
    rankOne ℂ (z • v) (z • v) = rankOne ℂ v v := by
  have h : (conj z) * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hz]
    norm_num
  ext x
  simp only [rankOne_apply, inner_smul_left, smul_smul]
  rw [mul_right_comm, h, one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The outer-product matrix acts by the inner-product-space rank-one operator. -/
theorem to_euclidean_clm_vec_mul_vec (u : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (Matrix.vecMulVec (WithLp.ofLp u) (star (WithLp.ofLp u))) =
      rankOne ℂ u u := by
  have h := congrArg (Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := ι))
    (InnerProductSpace.symm_toEuclideanLin_rankOne u u)
  rw [LinearEquiv.apply_symm_apply] at h
  apply ContinuousLinearMap.coe_injective
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact h.symm

/-- The Euclidean operator norm of a finite outer-product difference has the exact
squared-overlap formula. -/
theorem matrix_norm_vec_mul_vec_sub {u v : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖Matrix.vecMulVec (WithLp.ofLp u) (star (WithLp.ofLp u)) -
      Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))‖ =
      Real.sqrt (1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub, to_euclidean_clm_vec_mul_vec,
    to_euclidean_clm_vec_mul_vec, norm_rank_one_sub hu hv]

end Qatlib.Foundations.PureStateMath.RayDistance.ProjectorGeometry
