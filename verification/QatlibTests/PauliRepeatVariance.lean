/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MultiShotShad22.MainResults.PauliRepeat
import Mathlib.Tactic

/-!
# Ordinary consumers of the repeated Pauli measurement variance

[ZhouLiuMulti23], Eq. (14), separates settings from copies by considering
states with Pauli expectation zero and states with squared Pauli expectation
one. This file applies the imported theorem to both cases.
-/

namespace QatlibTests.PauliRepeatVariance

open Qatlib Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.MultiShotShad22.MainResults

set_option autoImplicit false

/-- With zero expectation, increasing either the number of settings or shots lowers variance. -/
theorem zero_mean_variance (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (w : Fin n → Option (Fin 3)) {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) (hzero : (Matrix.trace (tensorPauliWord n w * ρ)).re = 0) :
    (independentSampleLaw (fun _ : Fin M => settingShots (pauliAxisLaw n)
      (pauliSignLaw n ρ hρ) K)).variance (FinDist.avg (groupAverage (pauliShotValue w))) =
        (3 : ℝ) ^ tensorPauliWeight w / ((M : ℝ) * K) := by
  have h := pauli_repeat_variance n ρ hρ w hM hK
  dsimp only at h
  rw [h, hzero]
  simp [div_div, mul_comm]

/-- With squared expectation one, the variance depends only on the number of settings. -/
theorem unit_mean_variance (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (w : Fin n → Option (Fin 3)) {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) (hunit : (Matrix.trace (tensorPauliWord n w * ρ)).re ^ 2 = 1) :
    (independentSampleLaw (fun _ : Fin M => settingShots (pauliAxisLaw n)
      (pauliSignLaw n ρ hρ) K)).variance (FinDist.avg (groupAverage (pauliShotValue w))) =
        ((3 : ℝ) ^ tensorPauliWeight w - 1) / M := by
  have h := pauli_repeat_variance n ρ hρ w hM hK
  dsimp only at h
  rw [h, hunit]
  ring

end QatlibTests.PauliRepeatVariance
