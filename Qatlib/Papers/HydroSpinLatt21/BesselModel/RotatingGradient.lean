/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HydroSpinLatt21.BesselModel.GkTrajectory
public import Qatlib.Papers.HydroSpinLatt21.GKModel.SpatialBesselKernel

/-!
# Rotating second-order dynamics and the signed gradient model

[Saenz2021HydroSpinLattices], Methods, Eqs. (23)–(26) and (32).
Angular acceleration remains on the left. The rotating polar equation
retains the Rayleigh term and the signed Coriolis contribution
`-2 ṙ (Ω + ω) / r`. Freezing the radius and its derivative gives the
phase model driven by the signed Bessel pair gradient. The error budget
keeps the effects of radius variation, rotation, and the angular
wave-force approximation distinct. Grönwall's inequality transfers
the bound to the full lifted phase and angular velocity state.

See [the published article](https://doi.org/10.1038/s41586-021-03682-1).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.HydroSpinLatt21.BesselModel

open Set
open Qatlib.Papers.HydroSpinLatt21.BesselModel
open Qatlib.Papers.HydroSpinLatt21.GKModel
open Qatlib.Papers.HydroSpinLatt21.GKModel
open scoped NNReal

/-- The wave force in the reduced second-order system is the negative
phase derivative of the exact signed potential, with no sign restriction
on either coefficient. -/
theorem bessel_gk_force_eq_negative_phase_derivative (F k r L φ ψ : ℝ) :
    besselGkPairForce F k r L φ ψ =
      -deriv (fun x => besselSignedPairPotential F k r L x ψ) φ := by
  rw [(bessel_signed_pair_potential_hasDerivAt F k r L φ ψ).deriv, neg_neg]
  rfl

/-- The angular right-hand side of Eq. (32), with the receiving wave
force already expressed as an angular acceleration. -/
def rotatingAngularRhs (τ u₀ Ω r rd ω wave : ℝ) : ℝ :=
  rayleighDrift τ (u₀ / r) ω + wave - (2 * rd / r) * (Ω + ω)

/-- The explicit angular error from moving the orbit radius and keeping
radial drift in the rotating equation. -/
def rotatingRadiusError (τ u₀ Ω r₀ r rd ω : ℝ) : ℝ :=
  |r - r₀| * |r + r₀| * |ω| ^ 3 / (τ * u₀ ^ 2) +
    (2 * |rd| / r) * (|Ω| + |ω|)

/-- Freezing the orbit radius and approximating the angular interaction
changes the true angular acceleration by at most the sum of the wave
error and the explicit radius and rotation error. -/
theorem rotating_angular_acceleration_error (τ u₀ Ω r₀ r rd ω wave target ε ωdot : ℝ)
    (hτ : 0 < τ) (hu₀ : 0 < u₀) (hr : 0 < r)
    (he : |wave - target| ≤ ε)
    (hEq : ωdot = rotatingAngularRhs τ u₀ Ω r rd ω wave) :
    |ωdot - (rayleighDrift τ (u₀ / r₀) ω + target)| ≤
      ε + rotatingRadiusError τ u₀ Ω r₀ r rd ω := by
  have hR : rayleighDrift τ (u₀ / r) ω - rayleighDrift τ (u₀ / r₀) ω =
      -((r - r₀) * (r + r₀) * ω ^ 3) / (τ * u₀ ^ 2) := by
    unfold rayleighDrift
    field_simp [hτ.ne', hu₀.ne']
    ring
  have hRad : |rayleighDrift τ (u₀ / r) ω - rayleighDrift τ (u₀ / r₀) ω| =
      |r - r₀| * |r + r₀| * |ω| ^ 3 / (τ * u₀ ^ 2) := by
    rw [hR, abs_div, abs_neg, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ τ * u₀ ^ 2)]
  have hRot : |(2 * rd / r) * (Ω + ω)| ≤ (2 * |rd| / r) * (|Ω| + |ω|) := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hr, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
  rw [hEq]
  unfold rotatingAngularRhs rotatingRadiusError
  let drift := rayleighDrift τ (u₀ / r) ω - rayleighDrift τ (u₀ / r₀) ω
  let rot := (2 * rd / r) * (Ω + ω)
  calc
    _ = |(wave - target) + (drift - rot)| := by congr 1; dsimp [drift, rot]; ring
    _ ≤ |wave - target| + |drift - rot| := abs_add_le _ _
    _ ≤ |wave - target| + (|drift| + |rot|) := by
      apply add_le_add le_rfl
      simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le drift (-rot)
    _ ≤ _ := add_le_add he (add_le_add hRad.le hRot)

/-- On a time interval where the velocity is bounded and the radial
and wave error budgets hold at every site, the distance from the
second-order signed gradient dynamics has an explicit Grönwall bound.
The first state component retains the exact kinematics `ϕ̇ = ω`. -/
theorem dist_rotating_gradient_trajectories {ι : Type*} [Fintype ι]
    (left right : ι → ι) (F k r₀ L m τ u₀ Ω R : ℝ)
    (hτ : 0 < τ) (hu₀ : 0 < u₀) :
    ∃ K : ℝ≥0, ∀ (a b δ eWave eRadius : ℝ) (q q' g : ℝ → AngularState ι)
      (r rd wave : ℝ → ι → ℝ),
      0 ≤ eWave → 0 ≤ eRadius →
      ContinuousOn q (Icc a b) → ContinuousOn g (Icc a b) →
      (∀ t ∈ Ico a b, HasDerivWithinAt q (q' t) (Ici t) t) →
      (∀ t ∈ Ico a b, HasDerivWithinAt g
        (gkLatticeRhs F k r₀ L m τ (u₀ / r₀) left right (g t)) (Ici t) t) →
      (∀ t ∈ Ico a b, ∀ i, |(q t).2 i| ≤ R) →
      (∀ t ∈ Ico a b, ∀ i, |(g t).2 i| ≤ R) →
      (∀ t ∈ Ico a b, (q' t).1 = (q t).2) →
      (∀ t ∈ Ico a b, ∀ i, 0 < r t i) →
      (∀ t ∈ Ico a b, ∀ i,
        (q' t).2 i = rotatingAngularRhs τ u₀ Ω (r t i) (rd t i) ((q t).2 i) (wave t i)) →
      (∀ t ∈ Ico a b, ∀ i, rotatingRadiusError τ u₀ Ω r₀ (r t i) (rd t i) ((q t).2 i) ≤ eRadius) →
      (∀ t ∈ Ico a b, ∀ i, |wave t i -
        (besselGkPairForce F k r₀ L ((q t).1 i) ((q t).1 (left i)) +
          besselGkPairForce F k r₀ L ((q t).1 i) ((q t).1 (right i))) / (m * r₀)| ≤ eWave) →
      dist (q a) (g a) ≤ δ →
      ∀ t ∈ Icc a b, dist (q t) (g t) ≤ gronwallBound δ K (eWave + eRadius) (t - a) := by
  obtain ⟨K, hK⟩ := gkLatticeRhs_lipschitz F k r₀ L m τ (u₀ / r₀) R left right
  refine ⟨K, ?_⟩
  intro a b δ eWave eRadius q q' g r rd wave heW heR hq hg hq' hg' hqvel hgvel
    hkin hpos hEq hrad hW hinit
  let v := gkLatticeRhs F k r₀ L m τ (u₀ / r₀) left right
  have hResidual (t : ℝ) (ht : t ∈ Ico a b) : dist (q' t) (v (q t)) ≤ eWave + eRadius := by
    apply gk_state_residual_le F k r₀ L m τ (u₀ / r₀) left right (q t) (q' t)
      (add_nonneg heW heR) (hkin t ht)
    intro i
    exact (rotating_angular_acceleration_error τ u₀ Ω r₀ (r t i) (rd t i)
      ((q t).2 i) (wave t i) _ eWave ((q' t).2 i) hτ hu₀ (hpos t ht i)
      (hW t ht i) (hEq t ht i)).trans (add_le_add le_rfl (hrad t ht i))
  have hExact (t : ℝ) (_ : t ∈ Ico a b) : dist (v (g t)) (v (g t)) ≤ 0 := by simp
  simpa only [add_zero] using
    (dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ => v) (s := fun _ => {x | ∀ i, |x.2 i| ≤ R})
      (fun _ _ => hK) hq hq' hResidual hqvel hg hg' hExact hgvel hinit)

end Qatlib.Papers.HydroSpinLatt21.BesselModel
