/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.SourceDynamics
public import Qatlib.Papers.ImagDBrak24.MainResults.Cooling
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Invariant plane of the exact QITE-DBI step

For a normalized vector `ψ` let `P` be its projector, `E` its mean
energy, and `V` its variance. The commutator `K=[P,H]` sends `ψ`
to `(E-H)ψ` and sends this tangent back to `-V ψ`.
This computes the rotation in arXiv:2412.04554v2, Equation (59).
Here the Hamiltonian is diagonal in the supplied spectral coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.DBIPlane

open Matrix
open Qatlib.Foundations.PureStateMath

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The instantaneous velocity of the normalized imaginary-time curve. -/
def tangent (lam : ι → ℝ) (ψ : ι → ℂ) (i : ι) : ℂ :=
  ((expectedEnergy lam ψ - lam i : ℝ) : ℂ) * ψ i

/-- The sign of the commutator is fixed by the order in Equation (59). -/
def generator (lam : ι → ℝ) (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  commutator (pureState ψ) (diagHam lam)

omit [DecidableEq ι] in
/-- An expectation in spectral coordinates is the weighted real sum. -/
theorem vdot_diagonal (ψ : ι → ℂ) (f : ι → ℝ) :
    vdot ψ (fun i => (f i : ℂ) * ψ i) = ((∑ i, f i * weight ψ i : ℝ) : ℂ) := by
  unfold vdot weight
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, star_mul_self_eq_normSq]

/-- The first column of the commutator on the invariant plane. -/
theorem generator_state (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) :
    generator lam ψ *ᵥ ψ = tangent lam ψ := by
  rw [generator, commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    pureState_mulVec_self hψ, pureState_mulVec]
  have he : diagHam lam *ᵥ ψ = fun i => (lam i : ℂ) * ψ i := by
    ext i
    simp [diagHam, mulVec_diagonal]
  rw [he, vdot_diagonal]
  funext i
  simp only [tangent, expectedEnergy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, sub_mul]

omit [DecidableEq ι] in
/-- The initial state is orthogonal to its velocity. -/
theorem tangent_orthogonal (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) :
    vdot ψ (tangent lam ψ) = 0 := by
  unfold tangent
  rw [vdot_diagonal]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weight, show normSq ψ = 1 from hψ,
    mul_one, expectedEnergy, sub_self, Complex.ofReal_zero]

omit [DecidableEq ι] in
/-- The squared speed on the plane equals the energy variance. -/
theorem tangent_norm (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) :
    normSq (tangent lam ψ) = energyVariance lam ψ := by
  rw [energyVariance_centered lam hψ]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [tangent, Complex.normSq_mul, Complex.normSq_ofReal, weight]
  ring

/-- The second column of the generator closes the invariant plane. -/
theorem generator_tangent (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) :
    generator lam ψ *ᵥ tangent lam ψ = (-(energyVariance lam ψ : ℂ)) • ψ := by
  rw [generator, commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    pureState_mulVec, pureState_mulVec, tangent_orthogonal lam hψ, zero_smul, mulVec_zero, sub_zero]
  have he : diagHam lam *ᵥ tangent lam ψ =
      fun i => ((lam i * (expectedEnergy lam ψ - lam i) : ℝ) : ℂ) * ψ i := by
    funext i
    simp [diagHam, mulVec_diagonal, tangent, mul_assoc]
  rw [he, vdot_diagonal]
  congr 1
  rw [← Complex.ofReal_neg]
  congr 1
  calc
    _ = ∑ i, (expectedEnergy lam ψ * (lam i * weight ψ i) - lam i ^ 2 * weight ψ i) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      unfold energyVariance secondMoment expectedEnergy
      ring

/-- Every real step is unitary, including for a repeated eigenvalue or
a zero-variance input. -/
theorem step_unitary (lam : ι → ℝ) (ψ : ι → ℂ) (s : ℝ) :
    realEvolve (generator lam ψ) s ∈ Matrix.unitaryGroup ι ℂ := by
  apply exp_unitary_of_skewHermitian
  have he := (diagHam_hermitian lam).eq
  simp only [generator, commutator, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
    he, (pureState_isHermitian ψ).eq, Complex.star_def, Complex.conj_ofReal, ← smul_neg, neg_sub]

/-- The exact DBI step preserves the source model's normalization. -/
theorem step_normalized (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) (s : ℝ) :
    IsState (dbiStep lam s ψ) := by
  exact (isState_iff_normalized _).mpr
    (normalized_applyGate (step_unitary lam ψ s) ((isState_iff_normalized _).mp hψ))

end Qatlib.Papers.ImagDBrak24.MainResults.DBIPlane
