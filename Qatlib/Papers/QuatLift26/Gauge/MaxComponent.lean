/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.LinearGaugeClassification
public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.SeedChartTransfer
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Fixing the Clebsch phase by a maximal complex component

[QuatLift26], Theorem 3 and equations (18)–(19) use the left circle action
on unit quaternions. We prove velocity rigidity and fix the residual constant
phase at a specified point, including the first-component tie convention.
The periodic existence result assumes a reference solenoidal lift with the
desired velocity.

[Article](https://doi.org/10.1007/s11433-026-2992-9)
-/

@[expose] public section

open scoped Quaternion ContDiff
open Qatlib.Concepts.EffectiveGauge.HopfAtlas

namespace Qatlib.Papers.QuatLift26.Gauge

noncomputable section

/-- The modulus-maximizing complex component of `q = z₁ + z₂ j`, choosing
`z₁` at equality of the Euclidean moduli. -/
def maxComponent (q : ℍ) : ℂ :=
  let z : ℂ := ⟨q.re, q.imI⟩
  let w : ℂ := ⟨q.imJ, q.imK⟩
  if Complex.normSq w ≤ Complex.normSq z then z else w

/-- Equation (18) of [QuatLift26] requires the selected component to be positive real. -/
def HasPositiveMaxComponent (q : ℍ) : Prop :=
  (maxComponent q).im = 0 ∧ 0 < (maxComponent q).re

/-- The two complex coordinates of a quaternion have squared moduli adding to
the squared Euclidean norm, so the selected component of a unit quaternion is nonzero. -/
private theorem max_component_ne_zero (q : ℍ) (hq : ‖q‖ = 1) : maxComponent q ≠ 0 := by
  have hn := (normSq_eq_one_iff q).mpr hq
  simp only [Quaternion.normSq_def'] at hn
  unfold maxComponent
  dsimp only
  split <;> rename_i h
  all_goals
    intro he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp [Complex.normSq_apply] at h
    simp at hr hi
    simp [hr, hi] at h hn
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

/-- Left multiplication by a unit complex scalar preserves the branch of the
maximal-component selector and multiplies its value by that scalar. -/
private theorem max_component_mul (c q : ℍ) (hc : ‖c‖ = 1)
    (hi : c.imJ = 0 ∧ c.imK = 0) :
    maxComponent (c * q) = (⟨c.re, c.imI⟩ : ℂ) * maxComponent q := by
  let u : ℂ := ⟨c.re, c.imI⟩
  have hu : Complex.normSq u = 1 := by
    simpa [u, Complex.normSq_apply, Quaternion.normSq_def', hi.1, hi.2, pow_two]
      using (normSq_eq_one_iff c).mpr hc
  have h₁ : (⟨(c*q).re, (c*q).imI⟩ : ℂ) = u * ⟨q.re, q.imI⟩ := by
    apply Complex.ext <;> simp [u, hi.1, hi.2]
  have h₂ : (⟨(c*q).imJ, (c*q).imK⟩ : ℂ) = u * ⟨q.imJ, q.imK⟩ := by
    apply Complex.ext <;> simp [u, hi.1, hi.2]
  simp only [maxComponent, h₁, h₂, Complex.normSq_mul, hu, one_mul]
  split <;> rfl

/-- Every Euclidean unit quaternion admits a unique constant unit complex
multiplier making the component selected by (18) positive real. -/
theorem exists_unique_positive_max_component (q : ℍ) (hq : ‖q‖ = 1) :
    ∃! c : ℍ, ‖c‖ = 1 ∧ c.imJ = 0 ∧ c.imK = 0 ∧ HasPositiveMaxComponent (c * q) := by
  let z := maxComponent q
  have hz : z ≠ 0 := max_component_ne_zero q hq
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u : ℂ := star z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    simp [u, hp.ne']
  have huz : u * z = (‖z‖ : ℂ) := by
    change (star z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ)
    rw [div_mul_eq_mul_div₀]
    rw [show star z * z = (‖z‖ : ℂ)^2 from RCLike.conj_mul z]
    rw [pow_two, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  let c : ℍ := ⟨u.re, u.im, 0, 0⟩
  have hc : ‖c‖ = 1 := by
    apply (normSq_eq_one_iff c).mp
    simpa [c, Complex.normSq_apply, Quaternion.normSq_def', pow_two] using
      (show Complex.normSq u = 1 by simp [Complex.normSq_eq_norm_sq, hu])
  refine ⟨c, ⟨hc, rfl, rfl, ?_⟩, ?_⟩
  · unfold HasPositiveMaxComponent
    rw [max_component_mul c q hc ⟨rfl, rfl⟩, show (⟨c.re, c.imI⟩ : ℂ) = u from rfl, huz]
    simpa using hp
  · rintro d ⟨hd, hj, hk, hpos⟩
    let v : ℂ := ⟨d.re, d.imI⟩
    have hv : ‖v‖ = 1 := by
      have hvs : Complex.normSq v = 1 := by
        simpa [v, Complex.normSq_apply, Quaternion.normSq_def', hj, hk, pow_two]
          using (normSq_eq_one_iff d).mpr hd
      rw [Complex.norm_def, hvs, Real.sqrt_one]
    have hvz : v * z = (‖z‖ : ℂ) := by
      unfold HasPositiveMaxComponent at hpos
      rw [max_component_mul d q hd ⟨hj, hk⟩] at hpos
      have hreal : v * z = ((v * z).re : ℂ) := by
        apply Complex.ext
        · simp
        · exact hpos.1
      have hnorm : ‖v * z‖ = ‖z‖ := by rw [norm_mul, hv, one_mul]
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos.2] at hnorm
      rw [hreal, hnorm]
    have hvu : v = u := mul_right_cancel₀ hz (hvz.trans huz.symm)
    ext
    · exact congrArg Complex.re hvu
    · exact congrArg Complex.im hvu
    · exact hj
    · exact hk

/-- Quaternion conjugation commutes with multiplication by real scalars. -/
local instance : StarModule ℝ ℍ where
  star_smul r q := by ext <;> simp

/-- For nonzero circulation scale, two smooth Euclidean unit lifts of the same
spin with identical Clebsch velocities differ by a spatially constant left
phase. This proves [QuatLift26], Theorem 3 without needing periodicity. -/
theorem same_velocity_constant_phase (hbar : ℝ) (hhbar : hbar ≠ 0)
    (q r : QuaternionField) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (huq : ∀ x, ‖q x‖ = 1) (hur : ∀ x, ‖r x‖ = 1)
    (hh : ∀ x, hopf (r x) = hopf (q x)) (hv : velocity hbar r = velocity hbar q) :
    ∃ θ : ℝ, ∀ x, r x = phase θ * q x := by
  let z : QuaternionField := fun x => r x * star (q x)
  have hz : ContDiff ℝ ∞ z := hr.mul ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp hq)
  have hd (x : SpatialPoint) (j : Fin 3) :
      spatialPartial z x j = (0 : Fin 3 → ℝ) j • (iAxis * z x) := by
    have hj : hbar * connection r x j = hbar * connection q x j :=
      congrArg (fun f : SpatialPoint → SpatialPoint => f x j) hv
    rw [sameHopf_ratio_partial q r hq hr huq hur hh x j, mul_left_cancel₀ hhbar hj, sub_self]
    rfl
  have hc (x : SpatialPoint) : z x = z 0 := by
    have hzero : realGaugeLinear (0 : Fin 3 → ℝ) x = 0 := by
      simp [realGaugeLinear_apply]
    simpa [hzero, phase] using constantFibreDerivative_classification z hz 0 hd x
  have hu : ‖z 0‖ = 1 := sameHopf_ratio_norm (q 0) (r 0) (huq 0) (hur 0)
  have hi : (z 0).imJ = 0 ∧ (z 0).imK = 0 :=
    sameHopf_ratio_components (q 0) (r 0) (huq 0) (hur 0) (hh 0)
  let w : ℂ := ⟨(z 0).re, (z 0).imI⟩
  have hw : ‖w‖ = 1 := by
    have hws : Complex.normSq w = 1 := by
      rw [Complex.normSq_apply]
      change (z 0).re * (z 0).re + (z 0).imI * (z 0).imI = 1
      simpa only [Quaternion.normSq_def', pow_two, hi.1, hi.2, zero_mul, add_zero] using
        (normSq_eq_one_iff (z 0)).mpr hu
    rw [Complex.norm_def, hws, Real.sqrt_one]
  have he : phase w.arg = z 0 := by
    have hre := Complex.norm_mul_cos_arg w
    have him := Complex.norm_mul_sin_arg w
    rw [hw, one_mul] at hre him
    ext
    · calc
        (phase w.arg).re = Real.cos w.arg := by simp [phase, iAxis]
        _ = (z 0).re := hre
    · calc
        (phase w.arg).imI = Real.sin w.arg := by simp [phase, iAxis]
        _ = (z 0).imI := him
    · rw [hi.1]
      simp [phase, iAxis]
    · rw [hi.2]
      simp [phase, iAxis]
  exact ⟨w.arg, fun x => by rw [he, ← hc x]; exact (sameHopf_ratio_action _ _ (huq x)).symm⟩

/-- Given a smooth periodic solenoidal unit lift at the desired velocity,
there is exactly one lift with that spin and velocity satisfying the
maximal-component condition at `center`. This is the phase-fixing step
of [QuatLift26], Theorem 4. -/
theorem exists_unique_velocity_fixed_lift (hbar : ℝ) (hhbar : hbar ≠ 0)
    (q : QuaternionField) (hq : ContDiff ℝ ∞ q) (hu : ∀ x, ‖q x‖ = 1)
    (hp : IsPeriodicField q) (hs : IsSolenoidal q) (center : SpatialPoint) :
    ∃! r : QuaternionField, ContDiff ℝ ∞ r ∧ (∀ x, ‖r x‖ = 1) ∧
      IsPeriodicField r ∧ IsSolenoidal r ∧ (∀ x, hopf (r x) = hopf (q x)) ∧
      velocity hbar r = velocity hbar q ∧ HasPositiveMaxComponent (r center) := by
  obtain ⟨c, ⟨hc, hj, hk, hpos⟩, huniq⟩ := exists_unique_positive_max_component (q center) (hu center)
  refine ⟨constantLeftGauge c q, ⟨constantLeftGauge_contDiff c q hq,
    constantLeftGauge_norm c hc q hu, constantLeftGauge_periodic c q hp,
    constantLeftGauge_solenoidal c hc ⟨hj, hk⟩ q hq hs,
    constantLeftGauge_hopf c hc ⟨hj, hk⟩ q, ?_, hpos⟩, ?_⟩
  · funext x
    ext j
    exact congrArg (hbar * ·) (constantLeftGauge_connection c hc ⟨hj, hk⟩ q hq x j)
  · rintro r ⟨hr, hru, _, _, hhopf, hvel, hrpos⟩
    obtain ⟨θ, hθ⟩ := same_velocity_constant_phase hbar hhbar q r hq hr hu hru hhopf hvel
    have hcθ : phase θ = c := huniq (phase θ) ⟨phase_norm θ,
      by simp [phase, iAxis], by simp [phase, iAxis], hθ center ▸ hrpos⟩
    funext x
    rw [hθ, hcθ]
    rfl

end

end Qatlib.Papers.QuatLift26.Gauge
