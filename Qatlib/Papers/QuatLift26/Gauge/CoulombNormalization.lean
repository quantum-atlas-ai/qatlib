/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuatLift26.Gauge.MaxComponent
public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.GaugeUniqueness
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Periodic Coulomb normalization at a fixed connection mean

For [QuatLift26], Theorem 4, the reference lift supplies the mean that fixes
the harmonic part of the velocity. On the physical `2π`-periodic cube,
Poisson correction preserves that mean, and the maximal complex component
fixes the constant phase. The result assumes a smooth periodic unit lift
of the prescribed spin as input.
-/

@[expose] public section

open scoped Quaternion ContDiff BigOperators RealInnerProductSpace
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open Qatlib.Concepts.EffectiveGauge.RationalFlow
open Qatlib.Concepts.EffectiveGauge.TorusFourier

namespace Qatlib.Papers.QuatLift26.Gauge

noncomputable section

/-- The divergence of the Clebsch velocity is the real part of the conjugate
quaternion Laplacian paired with `i q`, scaled by the circulation constant.
This is the differential identity behind [QuatLift26], equation (7). -/
theorem divergence_velocity_eq_quaternion_laplacian (hbar : ℝ) (q : QuaternionField)
    (hq : ContDiff ℝ ∞ q) (x : SpatialPoint) :
    divergence (velocity hbar q) x =
      hbar * ∑ j : Fin 3, (star (spatialWordPartial q [j, j] x) * iAxis * q x).re := by
  unfold divergence velocity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let dq := spatialWordPartial q [j]
  have hfirst := ((hq.differentiable (by simp) x).hasFDerivAt).const_mul iAxis
  have hsecond := ((contDiff_spatialWordPartial q hq [j]).differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (fun y => hbar * ⟪iAxis * q y, dq y⟫) x (EuclideanSpace.single j 1) = _
  rw [((hfirst.inner ℝ hsecond).const_mul hbar).fderiv]
  change hbar * (⟪iAxis * q x, spatialWordPartial q [j, j] x⟫ +
    ⟪iAxis * dq x, dq x⟫) = _
  have hself : ⟪iAxis * dq x, dq x⟫ = 0 := by
    change connectionValue (dq x) (dq x) = 0
    rw [connectionValue_eq]
    ring
  rw [hself, add_zero]
  congr 1
  simp [Quaternion.inner_def, iAxis]
  ring

/-- A smooth real left phase preserves Euclidean unit length and spin.
The divergence of the circulation-normalized velocity increases by the
ordinary Euclidean Laplacian of the phase, as in [QuatLift26], Supplement Lemma 3. -/
theorem left_phase_divergence (q : QuaternionField) (θ : SpatialPoint → ℝ)
    (hq : ContDiff ℝ ∞ q) (hθ : ContDiff ℝ ∞ θ) (hu : ∀ x, ‖q x‖ = 1) :
    let r : QuaternionField := fun x => phase (θ x) * q x
    (∀ x, ‖r x‖ = 1 ∧ hopf (r x) = hopf (q x)) ∧
    ∀ x, divergence (velocity 1 r) x =
      divergence (velocity 1 q) x + ∑ j : Fin 3, spatialWordPartial θ [j, j] x := by
  dsimp only
  refine ⟨fun x => ⟨by simp [norm_mul, hu], hopf_phase _ _⟩, ?_⟩
  intro x
  have hfun (j : Fin 3) :
      (fun y => connection (fun z => phase (θ z) * q z) y j) =
        fun y => connection q y j + spatialWordPartial θ [j] y := by
    funext y
    exact connection_gauge_unit (hq.differentiable (by simp) y)
      (hθ.differentiable (by simp) y) (hu y) j
  unfold divergence velocity
  simp only [one_mul, hfun, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (spatialWordPartial_add (fun y => connection q y j) (spatialWordPartial θ [j])
    (contDiff_connection q hq j) (contDiff_spatialWordPartial θ hθ [j]) [j]) x

/-- Given a smooth periodic unit reference lift, there is exactly one smooth
periodic solenoidal unit lift of the same spin with its reference connection mean
and the positive maximal component at the specified center. The mean condition
also fixes the mean physical velocity for any fixed nonzero circulation scale. -/
theorem exists_unique_mean_fixed_lift
    (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (q : QuaternionField) (hq : ContDiff ℝ ∞ q) (hu : ∀ x, ‖q x‖ = 1)
    (hp : IsPeriodicField q) (hh : ∀ x, hopf (q x) = spinOfVector (v x))
    (center : SpatialPoint) :
    ∃! r : QuaternionField, ContDiff ℝ ∞ r ∧ (∀ x, ‖r x‖ = 1) ∧
      IsPeriodicField r ∧ IsSolenoidal r ∧ (∀ x, hopf (r x) = spinOfVector (v x)) ∧
      (∀ j, physicalCubeMean (fun x => connection r x j) =
        physicalCubeMean (fun x => connection q x j)) ∧ HasPositiveMaxComponent (r center) := by
  let s := poissonCorrectedLift q hq hp
  have hs := poissonCorrectedLift_contDiff q hq hp
  have hsu := poissonCorrectedLift_norm q hq hp hu
  have hsp := poissonCorrectedLift_periodic q hq hp
  have hss := poissonCorrectedLift_solenoidal q hq hp hu
  have hsh (x : SpatialPoint) : hopf (s x) = spinOfVector (v x) :=
    (poissonCorrectedLift_hopf q hq hp x).trans (hh x)
  obtain ⟨r, ⟨hr, hru, hrp, hrs, hrh, hrv, hrpos⟩, huniq⟩ :=
    exists_unique_velocity_fixed_lift 1 one_ne_zero s hs hsu hsp hss center
  have hrconn (x : SpatialPoint) (j : Fin 3) : connection r x j = connection s x j := by
    have h := congrArg (fun f : SpatialPoint → SpatialPoint => f x j) hrv
    simpa [velocity] using h
  refine ⟨r, ⟨hr, hru, hrp, hrs, fun x => (hrh x).trans (hsh x), ?_, hrpos⟩, ?_⟩
  · intro j
    rw [funext (fun x => hrconn x j)]
    exact poissonCorrectedLift_mean q hq hp hu j
  · rintro t ⟨ht, htu, htp, hts, hth, htm, htpos⟩
    obtain ⟨n, hn, _⟩ := sameSource_solenoidal_classification v hv s t hs ht hsu htu
      hsp htp hsh hth hss hts
    have hnzero (j : Fin 3) : (n j : ℝ) = 0 := by
      have h := htm j
      rw [funext (fun x => hn x j),
        physicalCubeMean_add _ _ (contDiff_connection s hs j).continuous continuous_const,
        physicalCubeMean_const, poissonCorrectedLift_mean q hq hp hu j] at h
      linarith
    apply huniq t
    refine ⟨ht, htu, htp, hts, fun x => (hth x).trans (hsh x).symm, ?_, htpos⟩
    funext x
    ext j
    change (1 : ℝ) * connection t x j = 1 * connection s x j
    rw [hn, hnzero, add_zero]

end

end Qatlib.Papers.QuatLift26.Gauge
