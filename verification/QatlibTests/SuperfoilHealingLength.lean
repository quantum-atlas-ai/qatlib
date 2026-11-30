/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SuperfoilLift19.GPEModel.HealingLength

/-!
# Healing length consumers

Concrete parameters `m = 2`, `g = 3`, `ℏ = 1`, `s = 1` give `c² = 3/2` and
`ξ² = 1/12`. They check the healing-length identities, the closed dispersion, the
crossover wave number, the phase and group speed limits, the exact stationary
healing profile and the parameter-free form of the radial vortex equation.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.SuperfoilLift19.GPEModel
open Qatlib.Papers.SuperfoilLift19.LiftForce
open Qatlib.Papers.SuperfoilLift19.Nucleation (localSoundSpeedSq)
open Filter
open scoped Real Topology

private theorem cSq : localSoundSpeedSq 3 2 (1 ^ 2) = 3 / 2 := by
  unfold localSoundSpeedSq
  norm_num

private theorem xiSq : healingLength 2 3 1 (1 ^ 2) ^ 2 = 1 / 12 := by
  rw [healingLength_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- The kinetic energy at the healing length equals the interaction energy. -/
example : 1 ^ 2 / (2 * 2 * healingLength 2 3 1 (1 ^ 2) ^ 2) = 3 * 1 ^ 2 :=
  kineticEnergy_eq_interactionEnergy_of_healingLength (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `(cξ)² = ℏ²/(2m²) = 1/8`. -/
example : localSoundSpeedSq 3 2 (1 ^ 2) * healingLength 2 3 1 (1 ^ 2) ^ 2 = 1 / 8 := by
  rw [localSoundSpeedSq_mul_healingLength_sq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- `c ξ = ℏ/(√2 m)`. -/
example : Real.sqrt (localSoundSpeedSq 3 2 (1 ^ 2)) * healingLength 2 3 1 (1 ^ 2) =
    1 / (Real.sqrt 2 * 2) :=
  soundSpeed_mul_healingLength (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The squared frequency `ω² = c²k²(1 + k²ξ²/2)`. -/
example (k : ℝ) :
    bogoliubovFrequency 2 3 1 1 k ^ 2 =
      localSoundSpeedSq 3 2 (1 ^ 2) * k ^ 2 * (1 + k ^ 2 * healingLength 2 3 1 (1 ^ 2) ^ 2 / 2) :=
  bogoliubovFrequency_sq_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) k

/-- The closed form `ω(k) = c k √(1 + k²ξ²/2)` for nonnegative wave numbers. -/
example {k : ℝ} (hk : 0 ≤ k) :
    bogoliubovFrequency 2 3 1 1 k =
      Real.sqrt (localSoundSpeedSq 3 2 (1 ^ 2)) * k *
        Real.sqrt (1 + k ^ 2 * healingLength 2 3 1 (1 ^ 2) ^ 2 / 2) :=
  bogoliubovFrequency_eq_of_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk

/-- With `c² = 3/2` and `ξ² = 1/12` the closed form reads `ω(k) = √(3/2) k √(1 + k²/24)`. -/
example {k : ℝ} (hk : 0 ≤ k) :
    bogoliubovFrequency 2 3 1 1 k = Real.sqrt (3 / 2) * k * Real.sqrt (1 + k ^ 2 / 24) := by
  rw [bogoliubovFrequency_eq_of_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk,
    xiSq, cSq]
  have h : k ^ 2 * (1 / 12) / 2 = k ^ 2 / 24 := by ring
  rw [h]

/-- The phase speed at the wave number zero is the sound speed. -/
example : bogoliubovPhaseSpeed 2 3 1 1 0 = Real.sqrt (localSoundSpeedSq 3 2 (1 ^ 2)) :=
  bogoliubovPhaseSpeed_zero _ _ _ _

/-- For positive wave numbers the closed form is the ratio `ω/k`. -/
example {k : ℝ} (hk : 0 < k) :
    bogoliubovPhaseSpeed 2 3 1 1 k = bogoliubovFrequency 2 3 1 1 k / k :=
  bogoliubovPhaseSpeed_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk

/-- The sound speed is a lower bound for the phase speed. -/
example (k : ℝ) : Real.sqrt (localSoundSpeedSq 3 2 (1 ^ 2)) ≤ bogoliubovPhaseSpeed 2 3 1 1 k :=
  soundSpeed_le_bogoliubovPhaseSpeed _ _ _ _ _

/-- The phase speed strictly increases with the wave number. -/
example : StrictMonoOn (bogoliubovPhaseSpeed 2 3 1 1) (Set.Ici 0) :=
  strictMonoOn_bogoliubovPhaseSpeed (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For nonzero wave numbers the phase speed strictly exceeds the sound speed. -/
example {k : ℝ} (hk : 0 < k) :
    Real.sqrt (localSoundSpeedSq 3 2 (1 ^ 2)) < bogoliubovPhaseSpeed 2 3 1 1 k :=
  soundSpeed_lt_bogoliubovPhaseSpeed (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk

/-- The phase speed is continuous. -/
example : Continuous (bogoliubovPhaseSpeed 2 3 1 1) := continuous_bogoliubovPhaseSpeed _ _ _ _

/-- The crossover wave number is `√2/ξ`. -/
example : crossoverWaveNumber 2 3 1 (1 ^ 2) * healingLength 2 3 1 (1 ^ 2) = Real.sqrt 2 :=
  crossoverWaveNumber_mul_healingLength (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The crossover wave number is `2mc/ℏ`. -/
example : crossoverWaveNumber 2 3 1 (1 ^ 2) = 2 * 2 * Real.sqrt (localSoundSpeedSq 3 2 (1 ^ 2)) / 1 :=
  crossoverWaveNumber_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At the crossover the squared frequency is twice the interaction term. -/
example : bogoliubovFrequency 2 3 1 1 (crossoverWaveNumber 2 3 1 (1 ^ 2)) ^ 2 =
    2 * localSoundSpeedSq 3 2 (1 ^ 2) * crossoverWaveNumber 2 3 1 (1 ^ 2) ^ 2 :=
  bogoliubovFrequency_sq_at_crossover (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The frequency approaches the free-particle dispersion. -/
example :
    Tendsto (fun k : ℝ => bogoliubovFrequency 2 3 1 1 k / (1 * k ^ 2 / (2 * 2))) atTop (𝓝 1) :=
  tendsto_bogoliubovFrequency_div_freeParticle (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The group velocity is the derivative of the frequency. -/
example {k : ℝ} (hk : 0 < k) :
    HasDerivAt (bogoliubovFrequency 2 3 1 1) (bogoliubovGroupVelocity 2 3 1 1 k) k :=
  hasDerivAt_bogoliubovFrequency (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk

/-- The group velocity at the wave number zero is the sound speed. -/
example : bogoliubovGroupVelocity 2 3 1 1 0 = Real.sqrt (localSoundSpeedSq 3 2 (1 ^ 2)) :=
  bogoliubovGroupVelocity_zero _ _ _ _

/-- The group velocity tends to the sound speed as the wave number tends to zero. -/
example :
    Tendsto (bogoliubovGroupVelocity 2 3 1 1) (𝓝 0)
      (𝓝 (Real.sqrt (localSoundSpeedSq 3 2 (1 ^ 2)))) := by
  rw [← bogoliubovGroupVelocity_zero 2 3 1 1]
  exact (continuousAt_bogoliubovGroupVelocity_zero 2 3 1 1).tendsto

/-- The group velocity approaches the free-particle speed. -/
example : Tendsto (fun k : ℝ => bogoliubovGroupVelocity 2 3 1 1 k / (1 * k / 2)) atTop (𝓝 1) :=
  tendsto_bogoliubovGroupVelocity_div_freeParticle (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The healing profile is an exact stationary solution away from its density zero. -/
example : StationaryGrossPitaevskiiAt 2 3 1 (3 * 1 ^ 2) (fun _ => 0)
    (fun q => ((healingKink 2 3 1 (1 ^ 2) q.1 : ℝ) : ℂ)) (1, 7) :=
  stationaryGrossPitaevskiiAt_healingKink (by norm_num) (by norm_num) (by norm_num) (by norm_num) _

/-- The healing profile is an exact stationary solution at its density zero too. -/
example : StationaryGrossPitaevskiiAt 2 3 1 (3 * 1 ^ 2) (fun _ => 0)
    (fun q => ((healingKink 2 3 1 (1 ^ 2) q.1 : ℝ) : ℂ)) (0, 0) :=
  stationaryGrossPitaevskiiAt_healingKink (by norm_num) (by norm_num) (by norm_num) (by norm_num) _

/-- The healing profile vanishes at the origin and is odd. -/
example : healingKink 2 3 1 (1 ^ 2) 0 = 0 := healingKink_zero _ _ _ _

example (x : ℝ) : healingKink 2 3 1 (1 ^ 2) (-x) = -(healingKink 2 3 1 (1 ^ 2) x) :=
  healingKink_neg _ _ _ _ _

/-- The healing profile approaches the far-field amplitude one. -/
example : Tendsto (healingKink 2 3 1 (1 ^ 2)) atTop (𝓝 1) := by
  have h := tendsto_healingKink_atTop (mass := 2) (gint := 3) (hbar := 1) (rho := 1 ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The healing profile approaches minus the far-field amplitude at minus infinity. -/
example : Tendsto (healingKink 2 3 1 (1 ^ 2)) atBot (𝓝 (-1)) := by
  have h := tendsto_healingKink_atBot (mass := 2) (gint := 3) (hbar := 1) (rho := 1 ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The first and second derivative of the healing profile at a point. -/
example (x : ℝ) :
    HasDerivAt (healingKink 2 3 1 (1 ^ 2))
      (Real.sqrt (1 ^ 2) * (1 - Real.tanh (x / healingKinkWidth 2 3 1 (1 ^ 2)) ^ 2) /
        healingKinkWidth 2 3 1 (1 ^ 2)) x :=
  hasDerivAt_healingKink _ _ _ _ _

example (x : ℝ) :
    HasDerivAt (deriv (healingKink 2 3 1 (1 ^ 2)))
      (-2 * Real.sqrt (1 ^ 2) * Real.tanh (x / healingKinkWidth 2 3 1 (1 ^ 2)) *
        (1 - Real.tanh (x / healingKinkWidth 2 3 1 (1 ^ 2)) ^ 2) / healingKinkWidth 2 3 1 (1 ^ 2) ^ 2) x :=
  hasDerivAt_deriv_healingKink _ _ _ _ _

/-- The planar wave of the healing profile has the profile's second derivative as
its Cartesian Laplacian. -/
example (q : ℝ × ℝ) :
    waveLaplacian (fun q => ((healingKink 2 3 1 (1 ^ 2) q.1 : ℝ) : ℂ)) q =
      ((-2 * Real.sqrt (1 ^ 2) * Real.tanh (q.1 / healingKinkWidth 2 3 1 (1 ^ 2)) *
        (1 - Real.tanh (q.1 / healingKinkWidth 2 3 1 (1 ^ 2)) ^ 2) /
        healingKinkWidth 2 3 1 (1 ^ 2) ^ 2 : ℝ) : ℂ) :=
  waveLaplacian_healingKinkWave _ _ _ _ _

private theorem deriv_linear : deriv (fun x : ℝ => x) = fun _ => 1 := funext fun a => deriv_id a

/-- The zero profile solves the radial vortex equation. -/
example (r : ℝ) : VortexAmplitudeEquation 2 3 1 (1 ^ 2) (fun _ => 0) r := by
  unfold VortexAmplitudeEquation
  simp

/-- The linear profile does not solve the radial vortex equation at `r = 1/2`,
where the residual is `-9/8`. -/
example : ¬ VortexAmplitudeEquation 2 3 1 (1 ^ 2) (fun x => x) (1 / 2) := by
  unfold VortexAmplitudeEquation
  simp only [deriv_linear, deriv_const]
  norm_num

/-- The scaled linear profile has the expected first derivative. -/
example (r : ℝ) :
    deriv (healingProfile 2 3 1 (1 ^ 2) (fun x => x)) r =
      healingLength 2 3 1 (1 ^ 2) * 1 / Real.sqrt (1 ^ 2) := by
  rw [deriv_healingProfile (f := fun x => x) _ _ _ _ differentiable_id r]
  simp only [deriv_linear]

/-- The radial vortex equation in healing-length units for the linear profile at
`r = 1/2`, with the scaled profile written out. -/
example :
    VortexAmplitudeEquation 2 3 1 (1 ^ 2) (fun x => x) (healingLength 2 3 1 (1 ^ 2) * (1 / 2)) ↔
      deriv (deriv (healingProfile 2 3 1 (1 ^ 2) (fun x => x))) (1 / 2) +
        deriv (healingProfile 2 3 1 (1 ^ 2) (fun x => x)) (1 / 2) / (1 / 2) -
        healingProfile 2 3 1 (1 ^ 2) (fun x => x) (1 / 2) / (1 / 2) ^ 2 +
        healingProfile 2 3 1 (1 ^ 2) (fun x => x) (1 / 2) -
        healingProfile 2 3 1 (1 ^ 2) (fun x => x) (1 / 2) ^ 3 = 0 :=
  by
  have h := vortexAmplitudeEquation_iff_healingProfile (mass := 2) (gint := 3) (hbar := 1)
    (rho := 1 ^ 2) (f := fun x => x) (hm := by norm_num) (hg := by norm_num) (hℏ := by norm_num)
    (hr := by norm_num) (hf := differentiable_id)
    (hdf := by rw [deriv_linear]; exact differentiable_const 1) (r := 1 / 2)
  exact h

/-- The far-field condition on a profile and on its scaled form agree. -/
example (f : ℝ → ℝ) :
    Tendsto f atTop (𝓝 1) ↔ Tendsto (healingProfile 2 3 1 (1 ^ 2) f) atTop (𝓝 1) :=
  by
  have h := tendsto_healingProfile_iff (mass := 2) (gint := 3) (hbar := 1) (rho := 1 ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (f := f)
  norm_num at h ⊢
  exact h

/-- The core condition on a profile and on its scaled form agree. -/
example (f : ℝ → ℝ) : healingProfile 2 3 1 (1 ^ 2) f 0 = 0 ↔ f 0 = 0 :=
  healingProfile_zero_eq_zero_iff (by norm_num)

#print axioms healingLength_sq
#print axioms kineticEnergy_eq_interactionEnergy_of_healingLength
#print axioms localSoundSpeedSq_mul_healingLength_sq
#print axioms soundSpeed_mul_healingLength
#print axioms bogoliubovFrequency_sq_eq
#print axioms bogoliubovFrequency_eq_of_nonneg
#print axioms bogoliubovPhaseSpeed_zero
#print axioms bogoliubovPhaseSpeed_eq
#print axioms soundSpeed_le_bogoliubovPhaseSpeed
#print axioms strictMonoOn_bogoliubovPhaseSpeed
#print axioms soundSpeed_lt_bogoliubovPhaseSpeed
#print axioms continuous_bogoliubovPhaseSpeed
#print axioms crossoverWaveNumber_mul_healingLength
#print axioms crossoverWaveNumber_eq
#print axioms bogoliubovFrequency_sq_at_crossover
#print axioms tendsto_bogoliubovFrequency_div_freeParticle
#print axioms hasDerivAt_bogoliubovFrequency
#print axioms continuousAt_bogoliubovGroupVelocity_zero
#print axioms bogoliubovGroupVelocity_zero
#print axioms tendsto_bogoliubovGroupVelocity_div_freeParticle
#print axioms hasDerivAt_healingKink
#print axioms hasDerivAt_deriv_healingKink
#print axioms waveLaplacian_healingKinkWave
#print axioms healingKink_zero
#print axioms healingKink_neg
#print axioms stationaryGrossPitaevskiiAt_healingKink
#print axioms tendsto_healingKink_atTop
#print axioms tendsto_healingKink_atBot
#print axioms deriv_healingProfile
#print axioms deriv_deriv_healingProfile
#print axioms vortexAmplitudeEquation_iff_healingProfile
#print axioms tendsto_healingProfile_iff
#print axioms healingProfile_zero_eq_zero_iff
