/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SuperfoilLift19.GPEModel.BogoliubovSound
public import Qatlib.Papers.SuperfoilLift19.LiftForce.StationaryMadelung
public import Qatlib.Papers.SuperfoilLift19.Nucleation.Compressibility

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The healing length, the dispersion crossover and the stationary healing profile

[Musser2019Superfoil], Eq. (1) and the paragraph following it,
[DOI](https://doi.org/10.1103/PhysRevLett.123.154502).
The paper fixes the far-field density `ρ`, the sound speed `c = √(gρ/m)` and the
healing length `ξ = ℏ/√(2mgρ)`, and uses `ξ` as the scale of the airfoil
potential and of the vortex cores. This module makes the role of `ξ` precise,
including its equivalent form `ξ = ℏ/(√2 m c)`.

* The healing length is the scale at which the kinetic energy `ℏ²/(2mξ²)` of a
  density modulation equals the interaction energy `gρ`; with `c` it satisfies
  `(cξ)² = ℏ²/(2m²)`.
* The Bogoliubov branch of
  `Qatlib.Papers.SuperfoilLift19.GPEModel.BogoliubovSound` reads
  `ω² = c²k²(1 + k²ξ²/2)`. The sound speed is the lower bound of all phase
  speeds, the phase speed is strictly increasing, and the interaction and
  quantum-pressure terms are equal at the crossover wave number `k_ξ = √2/ξ`.
  Beyond it the branch approaches the free-particle dispersion `ω = ℏk²/(2m)`
  in phase and group speed.
* Measured in units of `ξ` and of the far-field amplitude, the radial amplitude
  equation of a straight quantum vortex has no parameters, so `ξ` is the only
  length scale of the vortex core. The reduction of the Cartesian equation to
  the radial equation is not carried out here.
* The planar profile `√ρ tanh(x/(√2ξ))` is an exact stationary solution of the
  free equation with a density zero at the origin and far-field density `ρ`.
  It is a concrete instance of the scale, not a claim of the paper.

Existence of the vortex profile, the airfoil potential and the initial-value
problem are not covered.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SuperfoilLift19.GPEModel

open Qatlib.Papers.SuperfoilLift19.LiftForce
open Qatlib.Papers.SuperfoilLift19.Nucleation (localSoundSpeedSq)
open Filter
open scoped Real Topology

/-! ### The healing length -/

/-- The healing length `ξ = ℏ/√(2mgρ)`. -/
def healingLength (mass gint hbar rho : ℝ) : ℝ :=
  hbar / Real.sqrt (2 * mass * gint * rho)

/-- The healing length is positive for positive parameters. -/
theorem healingLength_pos {mass gint hbar rho : ℝ} (hm : 0 < mass) (hg : 0 < gint)
    (hh : 0 < hbar) (hr : 0 < rho) : 0 < healingLength mass gint hbar rho := by
  unfold healingLength
  exact div_pos hh (Real.sqrt_pos.2 (by positivity))

/-- The squared healing length is `ℏ²/(2mgρ)`. -/
theorem healingLength_sq {mass gint hbar rho : ℝ} (hm : 0 < mass) (hg : 0 < gint)
    (_hh : 0 < hbar) (hr : 0 < rho) :
    healingLength mass gint hbar rho ^ 2 = hbar ^ 2 / (2 * mass * gint * rho) := by
  unfold healingLength
  rw [div_pow, Real.sq_sqrt (by positivity)]

private theorem localSoundSpeedSq_nonneg {mass gint rho : ℝ} (hm : 0 < mass) (hg : 0 ≤ gint)
    (hr : 0 ≤ rho) : 0 ≤ localSoundSpeedSq gint mass rho := by
  unfold localSoundSpeedSq
  positivity

/-- The kinetic energy of a modulation at the scale of the healing length equals
the interaction energy `gρ`. -/
theorem kineticEnergy_eq_interactionEnergy_of_healingLength {mass gint hbar rho : ℝ}
    (hm : 0 < mass) (hg : 0 < gint) (_hh : 0 < hbar) (hr : 0 < rho) :
    hbar ^ 2 / (2 * mass * healingLength mass gint hbar rho ^ 2) = gint * rho := by
  rw [healingLength_sq hm hg _hh hr]
  field_simp

/-- The sound speed and the healing length are linked by `(cξ)² = ℏ²/(2m²)`. -/
theorem localSoundSpeedSq_mul_healingLength_sq {mass gint hbar rho : ℝ} (hm : 0 < mass)
    (hg : 0 < gint) (hh : 0 < hbar) (hr : 0 < rho) :
    localSoundSpeedSq gint mass rho * healingLength mass gint hbar rho ^ 2 =
      hbar ^ 2 / (2 * mass ^ 2) := by
  rw [healingLength_sq hm hg hh hr]
  unfold localSoundSpeedSq
  field_simp

/-- `c ξ = ℏ/(√2 m)`, the second form of the healing length stated in the paper. -/
theorem soundSpeed_mul_healingLength {mass gint hbar rho : ℝ} (hm : 0 < mass)
    (hg : 0 < gint) (hh : 0 < hbar) (hr : 0 < rho) :
    Real.sqrt (localSoundSpeedSq gint mass rho) * healingLength mass gint hbar rho =
      hbar / (Real.sqrt 2 * mass) := by
  have h1 := Real.sqrt_nonneg (localSoundSpeedSq gint mass rho)
  have h2 := (healingLength_pos hm hg hh hr).le
  have h3 : (0 : ℝ) ≤ hbar / (Real.sqrt 2 * mass) := (div_pos hh (mul_pos (by norm_num) hm)).le
  have hsq : (Real.sqrt (localSoundSpeedSq gint mass rho) * healingLength mass gint hbar rho) ^ 2 =
      (hbar / (Real.sqrt 2 * mass)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (localSoundSpeedSq_nonneg hm hg.le hr.le),
      localSoundSpeedSq_mul_healingLength_sq hm hg hh hr, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
  rw [← Real.sqrt_sq (mul_nonneg h1 h2), hsq, Real.sqrt_sq h3]

/-! ### The Bogoliubov branch in units of the sound speed and the healing length -/

/-- The squared Bogoliubov frequency of the positive branch reads
`ω² = c² k² (1 + k²ξ²/2)`. -/
theorem bogoliubovFrequency_sq_eq {mass hbar : ℝ} (hm : 0 < mass) (hℏ : 0 < hbar)
    {gint s : ℝ} (hg : 0 < gint) (hs : 0 < s) (k : ℝ) :
    bogoliubovFrequency mass gint hbar s k ^ 2 =
      localSoundSpeedSq gint mass (s ^ 2) * k ^ 2 *
        (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2) := by
  have hrel := bogoliubovFrequency_relation (s := s) hm hℏ.ne' hg.le k
  rw [healingLength_sq hm hg hℏ (sq_pos_of_pos hs)]
  refine mul_left_cancel₀ (pow_ne_zero 2 hℏ.ne') ?_
  rw [hrel]
  unfold localSoundSpeedSq
  unfold bogoliubovKinetic at hrel ⊢
  field_simp
  ring

/-- The positive branch in closed form for nonnegative wave numbers:
`ω(k) = c k √(1 + k²ξ²/2)`. -/
theorem bogoliubovFrequency_eq_of_nonneg {mass hbar : ℝ} (hm : 0 < mass) (hℏ : 0 < hbar)
    {gint s : ℝ} (hg : 0 < gint) (hs : 0 < s) {k : ℝ} (hk : 0 ≤ k) :
    bogoliubovFrequency mass gint hbar s k =
      Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) * k *
        Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2) := by
  have hsq := bogoliubovFrequency_sq_eq hm hℏ hg hs k
  have h1 : 0 ≤ bogoliubovFrequency mass gint hbar s k := by
    unfold bogoliubovFrequency
    positivity
  have h2 : 0 ≤ Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) * k *
      Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hk) (Real.sqrt_nonneg _)
  have hsq' : (Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) * k *
      Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2)) ^ 2 =
      bogoliubovFrequency mass gint hbar s k ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (localSoundSpeedSq_nonneg hm hg.le (sq_nonneg s)),
      Real.sq_sqrt (by positivity)]
    exact hsq.symm
  exact ((Real.sqrt_sq h1).symm.trans (congrArg Real.sqrt hsq').symm).trans (Real.sqrt_sq h2)

/-- The phase speed of the positive branch, written with its closed form so that
it extends to the wave number zero, where it equals the sound speed. -/
def bogoliubovPhaseSpeed (mass gint hbar s k : ℝ) : ℝ :=
  Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) *
    Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2)

/-- The phase speed extended to the wave number zero equals the sound speed. -/
theorem bogoliubovPhaseSpeed_zero (mass gint hbar s : ℝ) :
    bogoliubovPhaseSpeed mass gint hbar s 0 = Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) := by
  unfold bogoliubovPhaseSpeed
  simp

/-- For positive wave numbers the closed form is the ratio `ω/k`. -/
theorem bogoliubovPhaseSpeed_eq {mass hbar : ℝ} (hm : 0 < mass) (hℏ : 0 < hbar)
    {gint s : ℝ} (hg : 0 < gint) (hs : 0 < s) {k : ℝ} (hk : 0 < k) :
    bogoliubovPhaseSpeed mass gint hbar s k = bogoliubovFrequency mass gint hbar s k / k := by
  unfold bogoliubovPhaseSpeed
  rw [bogoliubovFrequency_eq_of_nonneg hm hℏ hg hs hk.le]
  field_simp

/-- The sound speed is a lower bound for the phase speed of every wave number. -/
theorem soundSpeed_le_bogoliubovPhaseSpeed (mass gint hbar s k : ℝ) :
    Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) ≤ bogoliubovPhaseSpeed mass gint hbar s k := by
  unfold bogoliubovPhaseSpeed
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (Real.one_le_sqrt.2 (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))))

/-- The phase speed is strictly increasing in the wave number. -/
theorem strictMonoOn_bogoliubovPhaseSpeed {mass hbar : ℝ} (hm : 0 < mass) (hℏ : 0 < hbar)
    {gint s : ℝ} (hg : 0 < gint) (hs : 0 < s) :
    StrictMonoOn (bogoliubovPhaseSpeed mass gint hbar s) (Set.Ici 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  unfold bogoliubovPhaseSpeed
  have hsnd : 0 < Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) := by
    unfold localSoundSpeedSq
    positivity
  refine mul_lt_mul_of_pos_left ?_ hsnd
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hξ : 0 < healingLength mass gint hbar (s ^ 2) ^ 2 / 2 := by
    exact div_pos (sq_pos_of_pos (healingLength_pos hm hg hℏ (sq_pos_of_pos hs))) (by norm_num)
  have h1 := mul_lt_mul_of_pos_right ((sq_lt_sq₀ hk₁ hk₂).mpr hlt) hξ
  nlinarith

/-- For nonzero wave numbers the phase speed strictly exceeds the sound speed. -/
theorem soundSpeed_lt_bogoliubovPhaseSpeed {mass hbar : ℝ} (hm : 0 < mass) (hℏ : 0 < hbar)
    {gint s : ℝ} (hg : 0 < gint) (hs : 0 < s) {k : ℝ} (hk : 0 < k) :
    Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) < bogoliubovPhaseSpeed mass gint hbar s k := by
  unfold bogoliubovPhaseSpeed
  have hsnd : 0 < Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) := by
    unfold localSoundSpeedSq
    positivity
  have hξ : 0 < healingLength mass gint hbar (s ^ 2) ^ 2 := sq_pos_of_pos (healingLength_pos hm hg hℏ (sq_pos_of_pos hs))
  have h1 : 1 < Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2) := by
    have h2 : 0 < k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2 := by positivity
    have h3 : Real.sqrt 1 < Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2) :=
      Real.sqrt_lt_sqrt (x := 1) (by norm_num) (by linarith)
    simpa using h3
  have h2 := mul_lt_mul_of_pos_left h1 hsnd
  nlinarith

/-- The phase speed is continuous, so the closed form extends the ratio `ω/k`
to the wave number zero with limit the sound speed. -/
theorem continuous_bogoliubovPhaseSpeed (mass gint hbar s : ℝ) :
    Continuous (bogoliubovPhaseSpeed mass gint hbar s) := by
  unfold bogoliubovPhaseSpeed
  fun_prop

private theorem tendsto_pow_two_atTop : Tendsto (fun k : ℝ => k ^ 2) atTop atTop := by
  have h : Tendsto (fun k : ℝ => k * k) atTop atTop := tendsto_mul_self_atTop
  simpa [sq] using h

/-- The wave number `k_ξ = √2/ξ` at which the interaction and quantum-pressure
terms of the squared frequency are equal. -/
def crossoverWaveNumber (mass gint hbar rho : ℝ) : ℝ :=
  Real.sqrt 2 / healingLength mass gint hbar rho

/-- The crossover wave number is `√2` in units of the healing length. -/
theorem crossoverWaveNumber_mul_healingLength {mass gint hbar rho : ℝ} (hm : 0 < mass)
    (hg : 0 < gint) (hh : 0 < hbar) (hr : 0 < rho) :
    crossoverWaveNumber mass gint hbar rho * healingLength mass gint hbar rho = Real.sqrt 2 := by
  unfold crossoverWaveNumber
  exact div_mul_cancel₀ _ (healingLength_pos hm hg hh hr).ne'

/-- `k_ξ = 2mc/ℏ`: the crossover wave number expressed with the sound speed. -/
theorem crossoverWaveNumber_eq {mass gint hbar rho : ℝ} (hm : 0 < mass) (hg : 0 < gint)
    (hh : 0 < hbar) (hr : 0 < rho) :
    crossoverWaveNumber mass gint hbar rho =
      2 * mass * Real.sqrt (localSoundSpeedSq gint mass rho) / hbar := by
  have hc : 0 < Real.sqrt (localSoundSpeedSq gint mass rho) := by
    unfold localSoundSpeedSq
    positivity
  have h := soundSpeed_mul_healingLength hm hg hh hr
  have hxi : healingLength mass gint hbar rho =
      hbar / (Real.sqrt 2 * mass * Real.sqrt (localSoundSpeedSq gint mass rho)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hm.ne') hc.ne')]
    calc healingLength mass gint hbar rho *
          (Real.sqrt 2 * mass * Real.sqrt (localSoundSpeedSq gint mass rho)) =
          Real.sqrt 2 * mass *
            (Real.sqrt (localSoundSpeedSq gint mass rho) * healingLength mass gint hbar rho) := by
          ring
      _ = Real.sqrt 2 * mass * (hbar / (Real.sqrt 2 * mass)) := by rw [h]
      _ = hbar := by field_simp
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hX : Real.sqrt 2 * mass * Real.sqrt (localSoundSpeedSq gint mass rho) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hm.ne') hc.ne'
  have hstep : Real.sqrt 2 / (hbar /
      (Real.sqrt 2 * mass * Real.sqrt (localSoundSpeedSq gint mass rho))) =
      Real.sqrt 2 * (Real.sqrt 2 * mass * Real.sqrt (localSoundSpeedSq gint mass rho)) / hbar := by
    field_simp [hh.ne', hX]
  unfold crossoverWaveNumber
  rw [hxi, hstep, eq_div_iff hh.ne', div_mul_cancel₀ _ hh.ne']
  calc Real.sqrt 2 * (Real.sqrt 2 * mass * Real.sqrt (localSoundSpeedSq gint mass rho)) =
      (Real.sqrt 2 * Real.sqrt 2) * (mass * Real.sqrt (localSoundSpeedSq gint mass rho)) := by ring
    _ = 2 * mass * Real.sqrt (localSoundSpeedSq gint mass rho) := by rw [h2]; ring

/-- At the crossover wave number the squared frequency is twice the
interaction term `c²k_ξ²`, so the two terms of the dispersion are equal. -/
theorem bogoliubovFrequency_sq_at_crossover {mass hbar : ℝ} (hm : 0 < mass) (hℏ : 0 < hbar)
    {gint s : ℝ} (hg : 0 < gint) (hs : 0 < s) :
    bogoliubovFrequency mass gint hbar s (crossoverWaveNumber mass gint hbar (s ^ 2)) ^ 2 =
      2 * localSoundSpeedSq gint mass (s ^ 2) *
        crossoverWaveNumber mass gint hbar (s ^ 2) ^ 2 := by
  rw [bogoliubovFrequency_sq_eq hm hℏ hg hs]
  have h := crossoverWaveNumber_mul_healingLength (rho := s ^ 2) hm hg hℏ (sq_pos_of_pos hs)
  have hpos : 0 < crossoverWaveNumber mass gint hbar (s ^ 2) :=
    div_pos (by norm_num) (healingLength_pos hm hg hℏ (sq_pos_of_pos hs))
  have hsq : crossoverWaveNumber mass gint hbar (s ^ 2) ^ 2 *
      healingLength mass gint hbar (s ^ 2) ^ 2 = 2 := by
    rw [← mul_pow, h, Real.sq_sqrt (by norm_num)]
  have hdiv : crossoverWaveNumber mass gint hbar (s ^ 2) ^ 2 *
      healingLength mass gint hbar (s ^ 2) ^ 2 / 2 = 1 := by
    rw [hsq]
    norm_num
  rw [hdiv]
  ring

/-- Beyond the crossover the positive branch approaches the free-particle
dispersion `ω = ℏk²/(2m)`. -/
theorem tendsto_bogoliubovFrequency_div_freeParticle {mass hbar : ℝ} (hm : 0 < mass)
    (hℏ : 0 < hbar) {gint s : ℝ} (hg : 0 < gint) (hs : 0 < s) :
    Tendsto (fun k : ℝ => bogoliubovFrequency mass gint hbar s k / (hbar * k ^ 2 / (2 * mass)))
      atTop (𝓝 1) := by
  have heq : ∀ k : ℝ, 0 < k →
      bogoliubovFrequency mass gint hbar s k / (hbar * k ^ 2 / (2 * mass)) =
        Real.sqrt (1 + 4 * mass * gint * s ^ 2 / (hbar ^ 2 * k ^ 2)) := by
    intro k hk
    have hsq := bogoliubovFrequency_sq_eq hm hℏ hg hs k
    have h1 : 0 ≤ bogoliubovFrequency mass gint hbar s k / (hbar * k ^ 2 / (2 * mass)) := by
      rcases eq_or_ne k 0 with hk0 | hk0
      · simp [hk0]
      · have hkpos : 0 < k ^ 2 := sq_pos_of_pos hk
        exact div_nonneg (by unfold bogoliubovFrequency; positivity)
          (div_pos (mul_pos hℏ hkpos) (by positivity)).le
    have h2 : 0 ≤ Real.sqrt (1 + 4 * mass * gint * s ^ 2 / (hbar ^ 2 * k ^ 2)) :=
      Real.sqrt_nonneg _
    rw [← Real.sqrt_sq h1]
    refine congrArg Real.sqrt ?_
    rw [div_pow, hsq, healingLength_sq hm hg hℏ (sq_pos_of_pos hs)]
    unfold localSoundSpeedSq
    field_simp
    ring
  have h0 : Tendsto (fun k : ℝ => 4 * mass * gint * s ^ 2 / (hbar ^ 2 * k ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ => hbar ^ 2 * k ^ 2) atTop atTop := by
      refine (tendsto_const_mul_atTop_of_pos (f := fun k : ℝ => k ^ 2) (l := atTop)
        (pow_pos hℏ 2)).mpr ?_
      exact tendsto_pow_two_atTop
    exact tendsto_const_nhds.div_atTop h1
  have h2 : Tendsto (fun k : ℝ => 1 + 4 * mass * gint * s ^ 2 / (hbar ^ 2 * k ^ 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have h3 : Tendsto (fun k : ℝ =>
      Real.sqrt (1 + 4 * mass * gint * s ^ 2 / (hbar ^ 2 * k ^ 2))) atTop (𝓝 1) :=
    by simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h2
  refine Tendsto.congr' (f₂ := fun k : ℝ =>
      bogoliubovFrequency mass gint hbar s k / (hbar * k ^ 2 / (2 * mass)))
    (f₁ := fun k : ℝ =>
    Real.sqrt (1 + 4 * mass * gint * s ^ 2 / (hbar ^ 2 * k ^ 2))) ?_ h3
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (heq k hk).symm

/-- The group velocity `dω/dk` of the positive branch in units of the sound
speed and the healing length. -/
def bogoliubovGroupVelocity (mass gint hbar s k : ℝ) : ℝ :=
  Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) * (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2) /
    Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2)

/-- The group velocity is the derivative of the positive branch. -/
theorem hasDerivAt_bogoliubovFrequency {mass hbar : ℝ} (hm : 0 < mass) (hℏ : 0 < hbar)
    {gint s : ℝ} (hg : 0 < gint) (hs : 0 < s) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (bogoliubovFrequency mass gint hbar s)
      (bogoliubovGroupVelocity mass gint hbar s k) k := by
  have heq : bogoliubovFrequency mass gint hbar s =ᶠ[𝓝 k]
      fun k => Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) * k *
        Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2) := by
    filter_upwards [Ioi_mem_nhds hk] with k hk'
    exact bogoliubovFrequency_eq_of_nonneg hm hℏ hg hs hk'.le
  rw [heq.hasDerivAt_iff]
  have hsqrt : HasDerivAt (fun k => Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2))
      (k * healingLength mass gint hbar (s ^ 2) ^ 2 /
        (2 * Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2))) k := by
    have hpos : (0 : ℝ) < 1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2 := by
      positivity
    have h1 : HasDerivAt (fun k : ℝ => k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2)
        (2 * k ^ (2 - 1) * 1 * healingLength mass gint hbar (s ^ 2) ^ 2) k :=
      ((hasDerivAt_id k).pow 2).mul_const _
    have h2 := h1.div_const 2
    have hinner : HasDerivAt (fun k => 1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2)
        (k * healingLength mass gint hbar (s ^ 2) ^ 2) k := by
      exact HasDerivAt.congr_deriv ((hasDerivAt_const (x := k) (c := (1 : ℝ))).add h2) (by ring_nf)
    have h : HasDerivAt (fun k => Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2))
        (1 / (2 * Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2)) *
          (k * healingLength mass gint hbar (s ^ 2) ^ 2)) k :=
      (Real.hasDerivAt_sqrt hpos.ne').comp k hinner
    convert h using 1
    field_simp
  have h : HasDerivAt (fun k => Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) * k *
      Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2)) _ k :=
    HasDerivAt.mul (x := k)
    ((hasDerivAt_const (x := k) (c := Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)))).mul
      (hasDerivAt_id k)) hsqrt
  refine HasDerivAt.congr_deriv h ?_
  unfold bogoliubovGroupVelocity
  have hA : (0 : ℝ) < 1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2 := by positivity
  set sqA : ℝ := Real.sqrt (1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2) with hsqA_def
  have hsqA : sqA ^ 2 = 1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2 := Real.sq_sqrt hA.le
  have hsne : sqA ≠ 0 := Real.sqrt_ne_zero'.2 hA
  field_simp [hsne]
  rw [hsqA]
  ring

/-- The group velocity is continuous at the wave number zero, where it equals
the sound speed: long waves are nondispersive to leading order. -/
theorem continuousAt_bogoliubovGroupVelocity_zero (mass gint hbar s : ℝ) :
    ContinuousAt (bogoliubovGroupVelocity mass gint hbar s) 0 := by
  unfold bogoliubovGroupVelocity
  have h1 : ContinuousAt (fun k : ℝ => 1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 / 2) 0 := by
    fun_prop
  have h2 : ContinuousAt (fun k : ℝ => 1 + k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2) 0 := by
    fun_prop
  refine (continuousAt_const.mul h2).div (Real.continuous_sqrt.continuousAt.comp h1) ?_
  simp

/-- The group velocity at the wave number zero equals the sound speed. -/
theorem bogoliubovGroupVelocity_zero (mass gint hbar s : ℝ) :
    bogoliubovGroupVelocity mass gint hbar s 0 = Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) := by
  unfold bogoliubovGroupVelocity
  simp

/-- Beyond the crossover the group velocity approaches the free-particle speed `ℏk/m`. -/
theorem tendsto_bogoliubovGroupVelocity_div_freeParticle {mass hbar : ℝ} (hm : 0 < mass)
    (hℏ : 0 < hbar) {gint s : ℝ} (hg : 0 < gint) (hs : 0 < s) :
    Tendsto (fun k : ℝ => bogoliubovGroupVelocity mass gint hbar s k / (hbar * k / mass))
      atTop (𝓝 1) := by
  have heq : ∀ k : ℝ, 0 < k →
      bogoliubovGroupVelocity mass gint hbar s k / (hbar * k / mass) =
        Real.sqrt (1 + 1 / ((k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2) *
          (k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 + 2))) := by
    intro k hk
    have h1 : 0 ≤ bogoliubovGroupVelocity mass gint hbar s k / (hbar * k / mass) := by
      unfold bogoliubovGroupVelocity
      positivity
    have h2 : 0 ≤ Real.sqrt (1 + 1 / ((k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2) *
          (k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 + 2))) :=
      Real.sqrt_nonneg _
    rw [← Real.sqrt_sq h1]
    refine congrArg Real.sqrt ?_
    rw [div_pow]
    unfold bogoliubovGroupVelocity
    rw [div_pow, mul_pow, Real.sq_sqrt (localSoundSpeedSq_nonneg hm hg.le (sq_nonneg s)),
      Real.sq_sqrt (by positivity)]
    rw [healingLength_sq hm hg hℏ (sq_pos_of_pos hs)]
    unfold localSoundSpeedSq
    field_simp
    ring
  have hk2 : Tendsto (fun k : ℝ => k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (f := fun k : ℝ => k ^ 2) (l := atTop)
      (sq_pos_of_pos (healingLength_pos hm hg hℏ (sq_pos_of_pos hs)))).mpr
      tendsto_pow_two_atTop
  have hden : Tendsto (fun k : ℝ => (k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2) *
      (k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 + 2)) atTop atTop :=
    hk2.atTop_mul_atTop₀
      (Filter.tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)) hk2)
  have h0 : Tendsto (fun k : ℝ => 1 / ((k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2) *
      (k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 + 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have h2 : Tendsto (fun k : ℝ => 1 + 1 / ((k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2) *
      (k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 + 2))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have h3 : Tendsto (fun k : ℝ =>
      Real.sqrt (1 + 1 / ((k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2) *
        (k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 + 2)))) atTop (𝓝 1) :=
    by simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h2
  refine Tendsto.congr' (f₂ := fun k : ℝ =>
      bogoliubovGroupVelocity mass gint hbar s k / (hbar * k / mass))
    (f₁ := fun k : ℝ =>
    Real.sqrt (1 + 1 / ((k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2) *
      (k ^ 2 * healingLength mass gint hbar (s ^ 2) ^ 2 + 2)))) ?_ h3
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (heq k hk).symm

/-! ### The stationary healing profile -/

/-- The hyperbolic tangent in exponential form. -/
private theorem tanh_eq_exp (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  rw [Real.exp_neg, h2]
  have h := Real.exp_ne_zero x
  field_simp

/-- The derivative of the hyperbolic tangent. -/
private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have ht : Real.tanh = fun x => (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := funext tanh_eq_exp
  rw [ht]
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * x)) x := by
    simpa [Function.comp_def, mul_one, mul_comm] using
      (Real.hasDerivAt_exp (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have h := (hexp.sub_const 1).div (hexp.add_const 1) (by positivity)
  convert h using 1
  field_simp
  ring

/-- The second derivative of the hyperbolic tangent. -/
private theorem hasDerivAt_deriv_tanh (x : ℝ) :
    HasDerivAt (deriv Real.tanh) (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
  have h0 : deriv Real.tanh = fun x => 1 - Real.tanh x ^ 2 :=
    funext fun y => (hasDerivAt_tanh y).deriv
  rw [h0]
  have h1 : HasDerivAt (Real.tanh ^ 2)
      (2 * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2)) x := (hasDerivAt_tanh x).pow 2
  have h2 := (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub h1
  exact HasDerivAt.congr_deriv h2 (by ring_nf)

/-- The derivative of a rescaled hyperbolic tangent. -/
private theorem hasDerivAt_tanh_scaled (W : ℝ) (x : ℝ) :
    HasDerivAt (fun x => Real.tanh (x / W)) ((1 - Real.tanh (x / W) ^ 2) / W) x := by
  simpa [Function.comp_def, div_eq_mul_inv] using
    (hasDerivAt_tanh (x / W)).comp x ((hasDerivAt_id x).div_const W)

/-- The width `√2 ξ` of the planar healing profile. -/
def healingKinkWidth (mass gint hbar rho : ℝ) : ℝ :=
  Real.sqrt 2 * healingLength mass gint hbar rho

/-- The planar healing profile `√ρ tanh(x/(√2ξ))`. -/
def healingKink (mass gint hbar rho : ℝ) (x : ℝ) : ℝ :=
  Real.sqrt rho * Real.tanh (x / healingKinkWidth mass gint hbar rho)

/-- The first derivative of the healing profile. -/
theorem hasDerivAt_healingKink (mass gint hbar rho : ℝ) (x : ℝ) :
    HasDerivAt (healingKink mass gint hbar rho)
      (Real.sqrt rho * (1 - Real.tanh (x / healingKinkWidth mass gint hbar rho) ^ 2) /
        healingKinkWidth mass gint hbar rho) x := by
  unfold healingKink
  refine HasDerivAt.congr_deriv
    ((hasDerivAt_tanh_scaled (healingKinkWidth mass gint hbar rho) x).const_mul (Real.sqrt rho)) ?_
  ring

/-- The second derivative of the healing profile. -/
theorem hasDerivAt_deriv_healingKink (mass gint hbar rho : ℝ) (x : ℝ) :
    HasDerivAt (deriv (healingKink mass gint hbar rho))
      (-2 * Real.sqrt rho * Real.tanh (x / healingKinkWidth mass gint hbar rho) *
        (1 - Real.tanh (x / healingKinkWidth mass gint hbar rho) ^ 2) /
        healingKinkWidth mass gint hbar rho ^ 2) x := by
  have h0 : deriv (healingKink mass gint hbar rho) =
      fun x => Real.sqrt rho * (1 - Real.tanh (x / healingKinkWidth mass gint hbar rho) ^ 2) /
        healingKinkWidth mass gint hbar rho :=
    funext fun y => (hasDerivAt_healingKink mass gint hbar rho y).deriv
  rw [h0]
  have h1 := (hasDerivAt_tanh_scaled (healingKinkWidth mass gint hbar rho) x).pow 2
  have h2 := (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub h1
  have h3 := (h2.const_mul (Real.sqrt rho)).div_const (healingKinkWidth mass gint hbar rho)
  refine HasDerivAt.congr_deriv h3 ?_
  ring_nf

/-- For a real profile with first and second derivatives, the planar wave built from
it has the second derivative along the first axis as its Cartesian Laplacian. -/
private theorem waveLaplacian_planarRealWave {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (q : ℝ × ℝ) :
    waveLaplacian (fun q => ((f q.1 : ℝ) : ℂ)) q = ((deriv (deriv f) q.1 : ℝ) : ℂ) := by
  have hderiv : ∀ (g : ℝ → ℝ) (a b : ℝ), HasDerivAt g b a →
      deriv (fun r => ((g (a + r) : ℝ) : ℂ)) 0 = ((b : ℝ) : ℂ) := by
    intro g a b hg
    have h1 : HasDerivAt (fun r : ℝ => a + r) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add a
    have hg' : HasDerivAt g b (a + 0) := by simpa using hg
    have h2 := hg'.comp 0 h1
    have h3 : HasDerivAt (fun r : ℝ => ((g (a + r) : ℝ) : ℂ)) ((b : ℝ) : ℂ) 0 :=
      by simpa [Function.comp_def, mul_one] using h2.ofReal_comp
    exact h3.deriv
  have e0 : ∀ s r : ℝ, (axisLine (axisLine q 0 s) 0 r).1 = q.1 + s + r := by
    intro s r
    simp [axisLine]
  have e1 : ∀ s r : ℝ, (axisLine (axisLine q 1 s) 1 r).1 = q.1 := by
    intro s r
    simp [axisLine]
  unfold waveLaplacian
  rw [Fin.sum_univ_two]
  simp only [e0, e1]
  have hinner : ∀ s : ℝ, deriv (fun r => ((f (q.1 + s + r) : ℝ) : ℂ)) 0 =
      ((deriv f (q.1 + s) : ℝ) : ℂ) := fun s =>
    hderiv f (q.1 + s) (deriv f (q.1 + s)) (hf _).hasDerivAt
  simp only [hinner]
  have houter : deriv (fun s => ((deriv f (q.1 + s) : ℝ) : ℂ)) 0 = ((deriv (deriv f) q.1 : ℝ) : ℂ) :=
    hderiv (deriv f) q.1 (deriv (deriv f) q.1) (hdf _).hasDerivAt
  rw [houter]
  simp

/-- The Cartesian Laplacian of the planar healing wave is the second derivative of
the healing profile along the first axis. -/
theorem waveLaplacian_healingKinkWave (mass gint hbar rho : ℝ) (q : ℝ × ℝ) :
    waveLaplacian (fun q => ((healingKink mass gint hbar rho q.1 : ℝ) : ℂ)) q =
      ((-2 * Real.sqrt rho * Real.tanh (q.1 / healingKinkWidth mass gint hbar rho) *
        (1 - Real.tanh (q.1 / healingKinkWidth mass gint hbar rho) ^ 2) /
        healingKinkWidth mass gint hbar rho ^ 2 : ℝ) : ℂ) := by
  rw [waveLaplacian_planarRealWave
    (fun _ => (hasDerivAt_healingKink mass gint hbar rho _).differentiableAt)
    (fun _ => (hasDerivAt_deriv_healingKink mass gint hbar rho _).differentiableAt) q]
  rw [(hasDerivAt_deriv_healingKink mass gint hbar rho q.1).deriv]

/-- The healing profile has a density zero at the origin. -/
theorem healingKink_zero (mass gint hbar rho : ℝ) :
    healingKink mass gint hbar rho 0 = 0 := by
  simp [healingKink]

/-- The healing profile is odd. -/
theorem healingKink_neg (mass gint hbar rho : ℝ) (x : ℝ) :
    healingKink mass gint hbar rho (-x) = -(healingKink mass gint hbar rho x) := by
  unfold healingKink
  rw [neg_div, Real.tanh_neg]
  ring

/-- The healing profile is an exact stationary solution of the free equation at
every point of the plane, with chemical potential `gρ`. -/
theorem stationaryGrossPitaevskiiAt_healingKink {mass gint hbar : ℝ} (hm : 0 < mass)
    (hg : 0 < gint) (hℏ : 0 < hbar) {rho : ℝ} (hr : 0 < rho) (q : ℝ × ℝ) :
    StationaryGrossPitaevskiiAt mass gint hbar (gint * rho) (fun _ => 0)
      (fun q => ((healingKink mass gint hbar rho q.1 : ℝ) : ℂ)) q := by
  unfold StationaryGrossPitaevskiiAt
  rw [waveLaplacian_healingKinkWave mass gint hbar rho q]
  have hnorm : ‖((healingKink mass gint hbar rho q.1 : ℝ) : ℂ)‖ ^ 2 =
      rho * Real.tanh (q.1 / healingKinkWidth mass gint hbar rho) ^ 2 := by
    rw [Complex.norm_real, healingKink, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.sqrt_pos.2 hr),
      mul_pow, sq_abs, Real.sq_sqrt hr.le]
  rw [hnorm]
  unfold healingKink
  have hreal : -(hbar ^ 2 / (2 * mass)) *
        (-2 * Real.sqrt rho * Real.tanh (q.1 / healingKinkWidth mass gint hbar rho) *
          (1 - Real.tanh (q.1 / healingKinkWidth mass gint hbar rho) ^ 2) /
          healingKinkWidth mass gint hbar rho ^ 2) +
      (0 + gint * (rho * Real.tanh (q.1 / healingKinkWidth mass gint hbar rho) ^ 2) - gint * rho) *
        (Real.sqrt rho * Real.tanh (q.1 / healingKinkWidth mass gint hbar rho)) = 0 := by
    have hkey : hbar ^ 2 / (2 * mass) * (2 / healingKinkWidth mass gint hbar rho ^ 2) =
        gint * rho := by
      unfold healingKinkWidth
      rw [mul_pow, Real.sq_sqrt (by norm_num), healingLength_sq hm hg hℏ hr]
      field_simp
    linear_combination (Real.sqrt rho * Real.tanh (q.1 / healingKinkWidth mass gint hbar rho) *
      (1 - Real.tanh (q.1 / healingKinkWidth mass gint hbar rho) ^ 2)) * hkey
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero] using
    congrArg Complex.ofReal hreal

/-- The hyperbolic tangent tends to one at infinity. -/
private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have ht : Real.tanh = fun x => 1 - 2 / (Real.exp (2 * x) + 1) := by
    funext x
    rw [tanh_eq_exp x]
    have h : Real.exp (2 * x) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [ht]
  have h1 : Tendsto (fun x : ℝ => 2 / (Real.exp (2 * x) + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have h2 : Tendsto (fun x : ℝ => 2 * x) atTop atTop := by
      simpa using (tendsto_const_mul_atTop_of_pos (f := fun x : ℝ => x) (l := atTop)
        (r := 2) (by norm_num)).mpr tendsto_id
    exact Filter.tendsto_atTop_mono (fun x => le_add_of_nonneg_right (by norm_num))
      (Real.tendsto_exp_atTop.comp h2)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-- The healing profile approaches the far-field amplitude `√ρ` at infinity. -/
theorem tendsto_healingKink_atTop {mass gint hbar rho : ℝ} (hm : 0 < mass) (hg : 0 < gint)
    (hℏ : 0 < hbar) (hr : 0 < rho) :
    Tendsto (healingKink mass gint hbar rho) atTop (𝓝 (Real.sqrt rho)) := by
  unfold healingKink
  have hW : 0 < healingKinkWidth mass gint hbar rho :=
    mul_pos (by norm_num) (healingLength_pos hm hg hℏ hr)
  have h1 : Tendsto (fun x : ℝ => x / healingKinkWidth mass gint hbar rho) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hW).mpr tendsto_id
  simpa using (tendsto_tanh_atTop.comp h1).const_mul (Real.sqrt rho)

/-- The healing profile approaches the opposite far-field amplitude at minus infinity. -/
theorem tendsto_healingKink_atBot {mass gint hbar rho : ℝ} (hm : 0 < mass) (hg : 0 < gint)
    (hℏ : 0 < hbar) (hr : 0 < rho) :
    Tendsto (healingKink mass gint hbar rho) atBot (𝓝 (-(Real.sqrt rho))) := by
  have h := (tendsto_healingKink_atTop hm hg hℏ hr).comp tendsto_neg_atBot_atTop
  have h2 : Tendsto (fun x => -(healingKink mass gint hbar rho x)) atBot (𝓝 (Real.sqrt rho)) := by
    simpa [Function.comp_def, healingKink_neg] using h
  simpa using h2.neg

/-! ### The radial vortex equation in units of the healing length -/

/-- The radial amplitude equation of a unit-charge straight vortex in the uniform
condensate of density `ρ`: `-(ℏ²/2m)(f'' + f'/r - f/r²) + g f³ = g ρ f`. -/
def VortexAmplitudeEquation (mass gint hbar rho : ℝ) (f : ℝ → ℝ) (r : ℝ) : Prop :=
  -(hbar ^ 2 / (2 * mass)) * (deriv (deriv f) r + deriv f r / r - f r / r ^ 2) +
    gint * f r ^ 3 - gint * rho * f r = 0

/-- A radial profile measured in units of the healing length and normalized to the
unit far-field amplitude. -/
def healingProfile (mass gint hbar rho : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  f (healingLength mass gint hbar rho * r) / Real.sqrt rho

/-- The first derivative of a profile scaled to healing-length units carries the
factor `ξ/√ρ`. -/
theorem deriv_healingProfile (mass gint hbar rho : ℝ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (r : ℝ) :
    deriv (healingProfile mass gint hbar rho f) r =
      healingLength mass gint hbar rho * deriv f (healingLength mass gint hbar rho * r) /
        Real.sqrt rho := by
  unfold healingProfile
  have h1 : HasDerivAt (fun r => f (healingLength mass gint hbar rho * r))
      (deriv f (healingLength mass gint hbar rho * r) * (healingLength mass gint hbar rho * 1)) r :=
    (hf _).hasDerivAt.comp r ((hasDerivAt_id r).const_mul _)
  simpa [mul_one, mul_comm] using (h1.div_const _).deriv

/-- The second derivative of a profile scaled to healing-length units carries the
factor `ξ²/√ρ`. -/
theorem deriv_deriv_healingProfile (mass gint hbar rho : ℝ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (r : ℝ) :
    deriv (deriv (healingProfile mass gint hbar rho f)) r =
      healingLength mass gint hbar rho ^ 2 * deriv (deriv f) (healingLength mass gint hbar rho * r) /
        Real.sqrt rho := by
  have h0 : deriv (healingProfile mass gint hbar rho f) =
      fun r => healingLength mass gint hbar rho * deriv f (healingLength mass gint hbar rho * r) /
        Real.sqrt rho :=
    funext fun y => deriv_healingProfile mass gint hbar rho hf y
  rw [h0]
  have h1 : HasDerivAt (fun r => deriv f (healingLength mass gint hbar rho * r))
      (deriv (deriv f) (healingLength mass gint hbar rho * r) *
        (healingLength mass gint hbar rho * 1)) r :=
    (hdf _).hasDerivAt.comp r ((hasDerivAt_id r).const_mul _)
  have h2 := (h1.const_mul (healingLength mass gint hbar rho)).div_const (Real.sqrt rho)
  rw [h2.deriv]
  ring

/-- Measured in units of the healing length and of the far-field amplitude, the radial
vortex equation has no parameters: `f` satisfies it at `ξ r` exactly when the scaled
profile `u = f(ξ ·)/√ρ` satisfies `u'' + u'/r - u/r² + u - u³ = 0` at `r`. -/
theorem vortexAmplitudeEquation_iff_healingProfile {mass gint hbar rho : ℝ} (hm : 0 < mass)
    (hg : 0 < gint) (hℏ : 0 < hbar) (hr : 0 < rho) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (r : ℝ) :
    VortexAmplitudeEquation mass gint hbar rho f (healingLength mass gint hbar rho * r) ↔
      deriv (deriv (healingProfile mass gint hbar rho f)) r +
        deriv (healingProfile mass gint hbar rho f) r / r -
        healingProfile mass gint hbar rho f r / r ^ 2 +
        healingProfile mass gint hbar rho f r - healingProfile mass gint hbar rho f r ^ 3 = 0 := by
  unfold VortexAmplitudeEquation
  rw [deriv_deriv_healingProfile mass gint hbar rho hf hdf r,
    deriv_healingProfile mass gint hbar rho hf r]
  unfold healingProfile
  have hkey : hbar ^ 2 / (2 * mass) = gint * rho * healingLength mass gint hbar rho ^ 2 := by
    rw [healingLength_sq hm hg hℏ hr]
    field_simp
  have hs : 0 < Real.sqrt rho := Real.sqrt_pos.2 hr
  have hξ : healingLength mass gint hbar rho ≠ 0 := (healingLength_pos hm hg hℏ hr).ne'
  rw [hkey]
  have key : -(gint * rho * healingLength mass gint hbar rho ^ 2) *
        (deriv (deriv f) (healingLength mass gint hbar rho * r) +
          deriv f (healingLength mass gint hbar rho * r) / (healingLength mass gint hbar rho * r) -
            f (healingLength mass gint hbar rho * r) / (healingLength mass gint hbar rho * r) ^ 2) +
      gint * f (healingLength mass gint hbar rho * r) ^ 3 -
      gint * rho * f (healingLength mass gint hbar rho * r) =
      -(gint * rho * Real.sqrt rho) *
        (healingLength mass gint hbar rho ^ 2 * deriv (deriv f) (healingLength mass gint hbar rho * r) /
            Real.sqrt rho +
          (healingLength mass gint hbar rho * deriv f (healingLength mass gint hbar rho * r) /
            Real.sqrt rho) / r -
          (f (healingLength mass gint hbar rho * r) / Real.sqrt rho) / r ^ 2 +
          f (healingLength mass gint hbar rho * r) / Real.sqrt rho -
          (f (healingLength mass gint hbar rho * r) / Real.sqrt rho) ^ 3) := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · subst hr0
      have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [mul_zero, h0, div_pow]
      simp only [div_zero]
      rw [show (Real.sqrt rho) ^ 3 = rho * Real.sqrt rho by
        rw [pow_succ, Real.sq_sqrt hr.le]]
      field_simp [Real.sqrt_ne_zero'.2 hr, hr.ne']
      ring
    · field_simp [hr0, hξ, hs.ne']
      rw [Real.sq_sqrt hr.le]
      ring
  rw [key]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left
      (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hg.ne' hr.ne') (Real.sqrt_ne_zero'.2 hr)))
  · intro h
    rw [h]
    simp

/-- The far-field amplitude condition is the same for a profile and its scaled form. -/
theorem tendsto_healingProfile_iff {mass gint hbar rho : ℝ} (hm : 0 < mass) (hg : 0 < gint)
    (hℏ : 0 < hbar) (hr : 0 < rho) {f : ℝ → ℝ} :
    Tendsto f atTop (𝓝 (Real.sqrt rho)) ↔
      Tendsto (healingProfile mass gint hbar rho f) atTop (𝓝 1) := by
  have hs : 0 < Real.sqrt rho := Real.sqrt_pos.2 hr
  have hξ : healingLength mass gint hbar rho ≠ 0 := (healingLength_pos hm hg hℏ hr).ne'
  constructor
  · intro h
    have h1 : Tendsto (fun r => healingLength mass gint hbar rho * r) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (f := fun r : ℝ => r) (l := atTop)
        (healingLength_pos hm hg hℏ hr)).mpr tendsto_id
    have h3 : Tendsto (fun r => f (healingLength mass gint hbar rho * r) / Real.sqrt rho)
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, div_self hs.ne'] using (h.comp h1).div_const (Real.sqrt rho)
    exact h3
  · intro h
    have h1 : Tendsto (fun R : ℝ => R / healingLength mass gint hbar rho) atTop atTop :=
      (tendsto_div_const_atTop_of_pos (healingLength_pos hm hg hℏ hr)).mpr tendsto_id
    have h3 : (fun R : ℝ => Real.sqrt rho *
        healingProfile mass gint hbar rho f (R / healingLength mass gint hbar rho)) = f := by
      funext R
      simp only [healingProfile]
      field_simp [hξ, Real.sqrt_ne_zero'.2 hr]
    have h4 : Tendsto (fun R : ℝ => Real.sqrt rho *
        healingProfile mass gint hbar rho f (R / healingLength mass gint hbar rho))
        atTop (𝓝 (Real.sqrt rho * 1)) :=
      (h.comp h1).const_mul (Real.sqrt rho)
    rw [h3] at h4
    simpa using h4

/-- The core condition is the same for a profile and its scaled form. -/
theorem healingProfile_zero_eq_zero_iff {mass gint hbar rho : ℝ} (hr : 0 < rho) {f : ℝ → ℝ} :
    healingProfile mass gint hbar rho f 0 = 0 ↔ f 0 = 0 := by
  simp [healingProfile, (Real.sqrt_pos.2 hr).ne']

end Qatlib.Papers.SuperfoilLift19.GPEModel
