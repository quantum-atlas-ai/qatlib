/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.VarTimeAmpAmp10.Estimate.AdaptiveDoublingEstimate
import Qatlib.Foundations.BornMetrics.EventProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # First stopping, positive stopped mass, and the zero-mass branch -/

set_option autoImplicit false

noncomputable section

namespace QatlibTests

open Qatlib.Papers.VarTimeAmpAmp10.Estimate
open Qatlib.Concepts.CircuitLang.XorOracle
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.VarTimeAmpAmp10.AmplCascade

open scoped ENNReal Matrix

example : firstAccepted (fun i => decide (2 ≤ i)) 2 = none := by decide

example : firstAccepted (fun i => decide (2 ≤ i)) 5 = some 2 := by decide

private def identityPreparation : Matrix (OReg 1 0) (OReg 1 0) ℂ := 1

private theorem identity_is_unitary :
    identityPreparation ∈ Matrix.unitaryGroup (OReg 1 0) ℂ :=
  (Matrix.unitaryGroup (OReg 1 0) ℂ).one_mem

private def markedSeed : OReg 1 0 := (fun _ => false, true, fun _ => false)

private theorem actual_mass_one : stoppedMass identityPreparation markedSeed (fun _ => true) = 1 := by
  have h := measureProb_smul_ket (by simp : ‖(1 : ℂ)‖ = 1) markedSeed
    (stopFinset (a := 1) (w := 0) (fun _ => true))
  simpa [stoppedMass, preparedAAState, ApplyGate, identityPreparation, stopFinset, markedSeed] using h

private theorem actual_mass_zero : stoppedMass identityPreparation markedSeed (fun _ => false) = 0 := by
  simp [stoppedMass, stopFinset, MeasureProb]

example : (3 / 4 : ℝ) ≤
    roundAcceptance 2 identityPreparation identity_is_unitary markedSeed (fun _ => true) 5 := by
  apply round_acceptance_ge
  rw [actual_mass_one, Real.sqrt_one, roundResolution]
  norm_num
  linarith [Real.pi_lt_four]

example :
    expectedCharge (roundAcceptance 2 identityPreparation identity_is_unitary markedSeed (fun _ => true))
      (roundOperations 2 identityPreparation markedSeed (fun _ => true)) < ⊤ := by
  have hp : 0 < stoppedMass identityPreparation markedSeed (fun _ => true) := by
    rw [actual_mass_one]
    norm_num
  exact lt_of_le_of_lt
    (adaptive_estimate_cost_and_confidence 2 identityPreparation identity_is_unitary markedSeed
      (fun _ => true) hp).2.1 ENNReal.ofReal_lt_top

example (i : ℕ) :
    roundAcceptance 2 identityPreparation identity_is_unitary markedSeed (fun _ => false) i = 0 :=
  round_acceptance_zero_of_zero_mass 2 i identityPreparation identity_is_unitary markedSeed
    (fun _ => false) actual_mass_zero

end QatlibTests
