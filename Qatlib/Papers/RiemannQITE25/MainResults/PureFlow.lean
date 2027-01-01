/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.PureState
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Normalized imaginary time as a double-bracket flow

The continuous-time identities in Sections 1–2 of
[Zander et al.](https://arxiv.org/abs/2504.01065v1) refer to the earlier
work of Gluza et al. This file derives them from the actual normalized
matrix exponential in Eq. (1), without choosing an eigenbasis.

* `density_hasDerivAt` turns the vector equation into the double bracket
  in Eqs. (2) and (5).
* `energy_hasDerivAt_of_doubleBracket` combines the loss derivative with
  the pure-state loss and variance identities.
* `ite_energy_hasDerivAt` and `ite_energy_antitone` apply this calculation
  to the full trajectory starting at any nonzero input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.PureFlow

open Matrix
open scoped Matrix.Norms.Frobenius
open Qatlib.Papers.DoubleBracket22.MainResults.Model (Mat commMat)
open Qatlib.Concepts.ImaginaryFlow.Normalize
open Qatlib.Papers.RiemannQITE25.MainResults.Geometry
open Qatlib.Papers.RiemannQITE25.MainResults.PureState

variable {d : ℕ}

/-- The unit-vector equation has velocity given by the negative energy residual. -/
def velocity (H : Mat d) (v : State d) : State d :=
  -toEuclideanLin H v + energy H v • v

private theorem doubleBracket_entry {H : Mat d} (hH : H.IsHermitian)
    {v : State d} (hv : ‖v‖ = 1) (i j : Fin d) :
    commMat (commMat (density v) H) (density v) i j =
      (velocity H v).ofLp i * star (v.ofLp j) + v.ofLp i * star ((velocity H v).ofLp j) := by
  let P := density v
  have hexpand : commMat (commMat P H) P =
      ((energy H v : ℂ) • P + (energy H v : ℂ) • P) - H * P - P * H := by
    calc
      _ = P * H * P + P * H * P - H * (P * P) - (P * P) * H := by
        unfold commMat
        noncomm_ring
      _ = _ := by rw [show P * H * P = _ from density_mul_hamiltonian hH v,
        show P * P = P from density_idempotent hv]
  have hleft : H * P = vecMulVec (H *ᵥ v.ofLp) (star v.ofLp) :=
    mul_vecMulVec H v.ofLp (star v.ofLp)
  have hright : P * H = vecMulVec v.ofLp (star (H *ᵥ v.ofLp)) := by
    change vecMulVec v.ofLp (star v.ofLp) * H = _
    rw [vecMulVec_mul, star_mulVec, hH.eq]
  have hvel (k : Fin d) : (velocity H v).ofLp k =
      -(H *ᵥ v.ofLp) k + (energy H v : ℂ) * v.ofLp k := by
    change -(H *ᵥ v.ofLp) k + energy H v • v.ofLp k = _
    rw [Complex.real_smul]
  have hp : P i j = v.ofLp i * star (v.ofLp j) := rfl
  rw [hexpand, hleft, hright, hvel, hvel]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, Pi.star_apply, hp, star_add, star_neg, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  ring

/-- Differentiating the rank-one projector converts the normalized vector
equation into the double-bracket equation at time `t`. -/
theorem density_hasDerivAt {H : Mat d} (hH : H.IsHermitian)
    {ψ : ℝ → State d} {t : ℝ} (hψ : ‖ψ t‖ = 1)
    (hd : HasDerivAt ψ (velocity H (ψ t)) t) :
    HasDerivAt (fun s => density (ψ s))
      (commMat (commMat (density (ψ t)) H) (density (ψ t))) t := by
  have hc (i : Fin d) : HasDerivAt (fun s => (ψ s).ofLp i) ((velocity H (ψ t)).ofLp i) t :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℂ) i).hasFDerivAt.comp_hasDerivAt t hd
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  rw [doubleBracket_entry hH hψ]
  exact (hc i).mul (hc j).star

/-- Equation (8) for any pure-state curve whose projector satisfies Eq. (2).
The state may carry an arbitrary time-dependent global phase. -/
theorem energy_hasDerivAt_of_doubleBracket {H : Mat d} (hH : H.IsHermitian)
    {ψ : ℝ → State d} (hψ : ∀ s, ‖ψ s‖ = 1) {t : ℝ}
    (hd : HasDerivAt (fun s => density (ψ s))
      (commMat (commMat (density (ψ t)) H) (density (ψ t))) t) :
    HasDerivAt (fun s => energy H (ψ s)) (-2 * variance H (ψ t)) t := by
  have hl := loss_hasDerivAt_doubleBracket hH (fun s => density_hermitian (ψ s)) hd
  have hf : (fun s => loss H (density (ψ s))) =
      fun s => energy H (ψ s) - (1 + ‖H‖ ^ 2) / 2 :=
    funext fun s => loss_density hH (hψ s)
  rw [hf, commutator_norm_sq hH (hψ t)] at hl
  rw [neg_mul]
  convert hl.add_const ((1 + ‖H‖ ^ 2) / 2) using 1
  exact funext fun _ => (sub_add_cancel _ _).symm

local instance (d : ℕ) : InnerProductSpace ℝ (State d) :=
  InnerProductSpace.rclikeToReal ℂ (State d)

/-- The imaginary-time trajectory of Eq. (1), normalized after applying
`exp(-t H)` to the input. -/
def trajectory (H : Mat d) (v : State d) (t : ℝ) : State d :=
  normalized (rawState H v t)

/-- Starting from a unit vector gives the specified initial state. -/
theorem ite_zero (H : Mat d) {v : State d} (hv : ‖v‖ = 1) : trajectory H v 0 = v := by
  simp [trajectory, rawState, normalized, hv]

/-- The normalized exponential remains on the unit sphere for all real times. -/
theorem ite_norm (H : Mat d) {v : State d} (hv : v ≠ 0) (t : ℝ) : ‖trajectory H v t‖ = 1 :=
  actual_normalized_norm H v hv t

/-- The vector trajectory has the imaginary-time velocity for every real time. -/
theorem ite_hasDerivAt (H : Mat d) {v : State d} (hv : v ≠ 0) (t : ℝ) :
    HasDerivAt (trajectory H v) (velocity H (trajectory H v t)) t :=
  actual_normalized_ode H v hv t

/-- The actual density trajectory stays on its initial orbit and follows
the negative normal gradient in Eqs. (4)–(5). -/
theorem ite_density_flow {H : Mat d} (hH : H.IsHermitian)
    {v : State d} (hv : v ≠ 0) (t : ℝ) :
    let A := fun s => density (trajectory H v s)
    let D := commMat (commMat (A t) H) (A t)
    A t ∈ orbit (A 0) ∧ IsNormalGradient H (A t) (-D) ∧ HasDerivAt A D t :=
  ⟨density_mem_orbit (ite_norm H hv 0) (ite_norm H hv t),
    (normal_gradient_iff hH (density_hermitian _)).mpr rfl,
    density_hasDerivAt hH (ite_norm H hv t) (ite_hasDerivAt H hv t)⟩

/-- Equation (8) for the normalized exponential from any nonzero input. -/
theorem ite_energy_hasDerivAt {H : Mat d} (hH : H.IsHermitian)
    {v : State d} (hv : v ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => energy H (trajectory H v s)) (-2 * variance H (trajectory H v t)) t :=
  energy_hasDerivAt_of_doubleBracket hH (ite_norm H hv) (ite_density_flow hH hv t).2.2

/-- The energy cannot increase under normalized imaginary-time evolution. -/
theorem ite_energy_antitone {H : Mat d} (hH : H.IsHermitian) {v : State d} (hv : v ≠ 0) :
    Antitone (fun s => energy H (trajectory H v s)) := by
  apply antitone_of_hasDerivAt_nonpos (ite_energy_hasDerivAt hH hv)
  intro t
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

/-- The energy derivative vanishes exactly at an eigenstate of the Hamiltonian. -/
theorem ite_energy_stationary_iff {H : Mat d} (hH : H.IsHermitian)
    {v : State d} (hv : v ≠ 0) (t : ℝ) :
    deriv (fun s => energy H (trajectory H v s)) t = 0 ↔
      toEuclideanLin H (trajectory H v t) = (energy H (trajectory H v t) : ℂ) • trajectory H v t := by
  rw [(ite_energy_hasDerivAt hH hv t).deriv]
  simp [variance, sub_eq_zero]

end Qatlib.Papers.RiemannQITE25.MainResults.PureFlow
