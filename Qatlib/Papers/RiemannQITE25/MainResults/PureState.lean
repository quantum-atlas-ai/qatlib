/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.Geometry
public import Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion
public import Qatlib.Concepts.Dynamics.StateDynamics.ImaginaryFlow.Normalize
import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.Information.States.PureStateMath.RayDistance.UnitaryAngle
import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.QuadraticTraceDistance
import Qatlib.Papers.BQPJonesPoly06.MainResults.Model.Unitary
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Ring

/-!
# Energy and variance of a pure state

[Zander et al.](https://arxiv.org/abs/2504.01065v1), Section 2,
specialize the orbit loss to a pure state in Eq. (7). The expressions here
use an arbitrary Hermitian matrix in the original coordinates. In particular,
`variance_centered_square` identifies the squared norm of the energy residual
with the expectation of the squared centered Hamiltonian from Eq. (8).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.PureState

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace
open Qatlib.Papers.DoubleBracket22.MainResults.Model (Mat commMat)
open Qatlib.Foundations.PureStateMath (Normalized)
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.RayDistance.UnitaryAngle
open Qatlib.Concepts.ImaginaryFlow.Normalize (State)
open Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion (outer)
open Qatlib.Papers.RiemannQITE25.MainResults.Geometry

variable {d : ℕ}

/-- The rank-one matrix used both in the flow and in the DB-QITE recursion. -/
def density (v : State d) : Mat d := outer v.ofLp

/-- The real expectation of the Hamiltonian. -/
def energy (H : Mat d) (v : State d) : ℝ :=
  (inner ℂ v (toEuclideanLin H v)).re

/-- The squared norm of the centered Hamiltonian applied to the state. -/
def variance (H : Mat d) (v : State d) : ℝ :=
  ‖toEuclideanLin H v - (energy H v : ℂ) • v‖ ^ 2

/-- A pure-state matrix is Hermitian. -/
theorem density_hermitian (v : State d) : (density v).IsHermitian :=
  outerProduct_isHermitian v.ofLp

/-- The pure-state projector associated with a unit vector has trace one. -/
theorem density_trace {v : State d} (hv : ‖v‖ = 1) : (density v).trace = 1 := by
  have h : Normalized v.ofLp := (normalized_iff_norm_toEuclidean_fromVec v.ofLp).mpr hv
  change (Qatlib.Foundations.PureStateMath.Reflection.outerProduct v.ofLp).trace = 1
  rw [trace_outerProduct, show (∑ i, ‖v.ofLp i‖ ^ 2) = 1 from h, Complex.ofReal_one]

/-- The pure-state matrix is idempotent when the vector has norm one. -/
theorem density_idempotent {v : State d} (hv : ‖v‖ = 1) : density v * density v = density v := by
  have h : Normalized v.ofLp := (normalized_iff_norm_toEuclidean_fromVec v.ofLp).mpr hv
  exact (Qatlib.Foundations.PureStateMath.Reflection.isOrthogonalProjector_outerProduct h).1

/-- Any two unit vectors determine density matrices on the same unitary orbit. -/
theorem density_mem_orbit {u v : State d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    density v ∈ orbit (density u) := by
  obtain ⟨e, he⟩ := Qatlib.Papers.BQPJonesPoly06.MainResults.Model.exists_unitary_apply_eq
    u v hu hv
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let U := e.toMatrix b.toBasis b.toBasis
  have hu' : toEuclideanLin U u = v := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    change Matrix.toLin b.toBasis b.toBasis
      (LinearMap.toMatrix b.toBasis b.toBasis (e : State d →ₗ[ℂ] State d)) u = v
    rw [Matrix.toLin_toMatrix]
    exact he
  have hU : U *ᵥ u.ofLp = v.ofLp := congrArg WithLp.ofLp hu'
  refine ⟨U, e.toMatrix_mem_unitaryGroup b b, ?_⟩
  change vecMulVec v.ofLp (star v.ofLp) = U * vecMulVec u.ofLp (star u.ofLp) * Uᴴ
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, hU]

/-- The expectation of a Hermitian matrix is real. -/
theorem inner_eq_energy {H : Mat d} (hH : H.IsHermitian) (v : State d) :
    inner ℂ v (toEuclideanLin H v) = (energy H v : ℂ) :=
  inner_generator_eq_energy (toEuclideanLin H).toContinuousLinearMap
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) v

/-- The matrix trace and the vector expectation give the same energy. -/
theorem trace_density_mul {H : Mat d} (hH : H.IsHermitian) (v : State d) :
    (density v * H).trace = (energy H v : ℂ) := by
  rw [← inner_eq_energy hH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact Qatlib.Concepts.MbqcFlow.FlowDecision.trace_outerProduct_mul_eq_quadratic v.ofLp H

/-- Compressing the Hamiltonian to the line of the state multiplies the
rank-one matrix by the energy. -/
theorem density_mul_hamiltonian {H : Mat d} (hH : H.IsHermitian) (v : State d) :
    density v * H * density v = (energy H v : ℂ) • density v := by
  have he : star v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = (energy H v : ℂ) := by
    rw [← inner_eq_energy hH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  change vecMulVec v.ofLp (star v.ofLp) * H * vecMulVec v.ofLp (star v.ofLp) =
    (energy H v : ℂ) • vecMulVec v.ofLp (star v.ofLp)
  rw [mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, he, vecMulVec_smul]

/-- Equation (7). On the orbit of a pure state the loss differs from
the energy by a constant depending only on `H`. -/
theorem loss_density {H : Mat d} (hH : H.IsHermitian) {v : State d} (hv : ‖v‖ = 1) :
    loss H (density v) = energy H v - (1 + ‖H‖ ^ 2) / 2 := by
  simp only [loss,
    Qatlib.Foundations.OperatorErrors.FrobeniusUnitary.frobenius_norm_sq_eq_trace_re,
    ((density_hermitian v).sub hH).eq, hH.eq, sub_mul, mul_sub, density_idempotent hv,
    trace_sub, density_trace hv, trace_mul_comm H (density v), trace_density_mul hH,
    Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  ring

private theorem action_sq (K : Mat d) (v : State d) :
    toEuclideanLin (K ^ 2) v = toEuclideanLin K (toEuclideanLin K v) := by
  apply WithLp.ofLp_injective 2
  change (K ^ 2) *ᵥ v.ofLp = K *ᵥ (K *ᵥ v.ofLp)
  rw [pow_two, mulVec_mulVec]

/-- The centered square in Eq. (8) has expectation equal to the nonnegative
real variance, in any basis. -/
theorem variance_centered_square {H : Mat d} (hH : H.IsHermitian) (v : State d) :
    inner ℂ v (toEuclideanLin ((H - (energy H v : ℂ) • 1) ^ 2) v) =
      (variance H v : ℂ) := by
  let K := H - (energy H v : ℂ) • (1 : Mat d)
  have hK : K.IsHermitian := hH.sub (isHermitian_one.smul (by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]))
  have hact : toEuclideanLin K v = toEuclideanLin H v - (energy H v : ℂ) • v := by
    simp only [K, map_sub, map_smul, toEuclideanLin_one, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
  rw [action_sq K, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hK) v,
    inner_self_eq_norm_sq_to_K, hact, variance, Complex.ofReal_pow]
  rfl

/-- For a unit vector the variance equals the second moment minus the
square of the energy. -/
theorem variance_second_moment {H : Mat d} (hH : H.IsHermitian)
    {v : State d} (hv : ‖v‖ = 1) :
    variance H v = (inner ℂ v (toEuclideanLin H (toEuclideanLin H v))).re - energy H v ^ 2 :=
  energy_variance_eq (toEuclideanLin H).toContinuousLinearMap
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) hv

/-- For a pure state, the squared Hilbert–Schmidt speed in Eq. (6)
is twice the energy variance in Eq. (8). -/
theorem commutator_norm_sq {H : Mat d} (hH : H.IsHermitian) {v : State d} (hv : ‖v‖ = 1) :
    ‖commMat (density v) H‖ ^ 2 = 2 * variance H v := by
  let P := density v
  have ha : (P * H * (P * H)).trace = ((energy H v ^ 2 : ℝ) : ℂ) := by
    rw [← mul_assoc, show P * H * P = _ from density_mul_hamiltonian hH v,
      smul_mul_assoc, trace_smul, smul_eq_mul, trace_density_mul hH, Complex.ofReal_pow, pow_two]
  have hb : (H * P * (H * P)).trace = ((energy H v ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, trace_mul_comm H, ← mul_assoc P H P, mul_assoc (P * H)]
    exact ha
  have hc : (H * P * (P * H)).trace = (energy (H ^ 2) v : ℂ) := by
    rw [← mul_assoc, mul_assoc H P P, show P * P = P from density_idempotent hv,
      mul_assoc, trace_mul_comm H, mul_assoc, ← pow_two]
    exact trace_density_mul (hH.pow 2) v
  have hd : energy (H ^ 2) v = (inner ℂ v (toEuclideanLin H (toEuclideanLin H v))).re := by
    rw [energy, action_sq]
  change ‖commMat P H‖ ^ 2 = _
  rw [Qatlib.Foundations.OperatorErrors.FrobeniusUnitary.frobenius_norm_sq_eq_trace_re,
    commMat, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    hH.eq, show Pᴴ = P from (density_hermitian v).eq,
    sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub,
    trace_mul_comm (P * H) (H * P), ha, hb, hc, variance_second_moment hH hv, hd]
  simp only [Complex.sub_re, Complex.ofReal_re]
  ring

end Qatlib.Papers.RiemannQITE25.MainResults.PureState
