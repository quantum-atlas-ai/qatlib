/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SuperfoilLift19.GPEModel.BogoliubovSound

/-!
# Bogoliubov sound speed consumers

Concrete constants check the exact uniform solution, the closed value of the
Bogoliubov frequency, the long-wave sound speed, the existence of a nonzero
plane wave on the branch, the failure of every nonzero plane wave off the
branch, and the exact quadratic remainder of the full equation.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.SuperfoilLift19.GPEModel
open Qatlib.Papers.SuperfoilLift19.LiftForce
open Qatlib.Papers.SuperfoilLift19.Nucleation (localSoundSpeedSq)
open Filter
open scoped Topology

/-- The uniform condensate with amplitude one and chemical potential three
solves the free equation at a concrete spacetime point. -/
example : GrossPitaevskiiAt 2 3 1 (fun _ => 0) (uniformCondensate 1 1 (3 * 1 ^ 2)) (0, 1, 2) :=
  grossPitaevskiiAt_uniformCondensate (by norm_num) 2 3 1 (0, 1, 2)

/-- The Bogoliubov frequency at unit wave number: `ε = 1/4` and `ω² = 25/16`. -/
example : bogoliubovFrequency 2 3 1 1 1 = 5 / 4 := by
  unfold bogoliubovFrequency bogoliubovKinetic
  norm_num
  rw [show (25 : ℝ) = (5 : ℝ) ^ 2 from by norm_num, Real.sqrt_sq (by norm_num),
    show (16 : ℝ) = (4 : ℝ) ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]

/-- The phase speed tends to the square root of the local sound speed
squared, here `√(3/2)`. -/
example :
    Tendsto (fun k : ℝ => bogoliubovFrequency 2 3 1 1 k / k) (𝓝[>] 0)
      (𝓝 (Real.sqrt (localSoundSpeedSq 3 2 (1 ^ 2)))) :=
  tendsto_bogoliubovPhaseSpeed (by norm_num) (by norm_num) (by norm_num)

/-- The defined frequency satisfies the Bogoliubov relation at unit wave number. -/
example :
    1 ^ 2 * bogoliubovFrequency 2 3 1 1 1 ^ 2 =
      bogoliubovKinetic 2 1 1 * (bogoliubovKinetic 2 1 1 + 2 * 3 * 1 ^ 2) :=
  bogoliubovFrequency_relation (by norm_num) (by norm_num) (by norm_num) 1

/-- A nonzero plane wave on the branch `k = 1`, `ω = 5/4` solves the
linearized equation everywhere. -/
example : ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧
    ∀ p, linearizedResidual 2 3 1 1 (bogoliubovPlaneWave 1 (5 / 4) u v) p = 0 :=
  exists_bogoliubovPlaneWave 2 3 1 1 1 (5 / 4) (by
    unfold bogoliubovKinetic
    norm_num)

/-- No nonzero plane wave with `k = 1` and `ω = 1` solves the linearized
equation: `1 ≠ 25/16`. -/
example (u v : ℂ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ p, linearizedResidual 2 3 1 1 (bogoliubovPlaneWave 1 1 u v) p ≠ 0 := by
  by_contra h
  push Not at h
  have hrel := bogoliubovRelation_of_linearizedPlaneWave 2 3 1 1 1 1 u v (by norm_num) huv h
  unfold bogoliubovKinetic at hrel
  norm_num at hrel

/-- On the branch the full residual of the perturbed condensate is exactly
the quadratic remainder, with no linear term left. -/
example : ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧
    ∀ p, gpeResidual 2 3 1 (fun _ => 0)
        (perturbedCondensate 1 1 (3 * 1 ^ 2) (bogoliubovPlaneWave 1 (5 / 4) u v)) p =
      -(3 : ℂ) * rotatingPhase 1 (3 * 1 ^ 2) p *
        quadraticRemainder 1 (bogoliubovPlaneWave 1 (5 / 4) u v p) := by
  obtain ⟨u, v, huv, h⟩ := exists_bogoliubovPlaneWave 2 3 1 1 1 (5 / 4) (by
    unfold bogoliubovKinetic
    norm_num)
  exact ⟨u, v, huv, fun p =>
    gpeResidual_perturbedCondensate_bogoliubovPlaneWave (by norm_num) 2 3 1 1 (5 / 4) u v h p⟩

/-- The nonlinear remainder vanishes for zero perturbation. -/
example (s : ℝ) : quadraticRemainder s 0 = 0 := by
  simp [quadraticRemainder]

#print axioms grossPitaevskiiAt_uniformCondensate
#print axioms gpeResidual_perturbedCondensate
#print axioms bogoliubovRelation_of_linearizedPlaneWave
#print axioms exists_bogoliubovPlaneWave
#print axioms gpeResidual_perturbedCondensate_bogoliubovPlaneWave
#print axioms bogoliubovFrequency_relation
#print axioms tendsto_bogoliubovPhaseSpeed
