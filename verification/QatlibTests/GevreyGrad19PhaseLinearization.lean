/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GevreyGrad19.MainResults.PhaseLinearization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Qatlib.Papers.GevreyGrad19.MainResults (uniformMean)
open Qatlib.Papers.GevreyGrad19.MainResults

namespace QatlibTests.GevreyGrad19PhaseLinearization

private noncomputable def linear (b : Bool) : ℝ := if b then 2 else 1

private noncomputable def smoothed (b : Bool) : ℝ :=
  3 + linear b + if b then 1 / 24 else -(1 / 24)

/-- The two residuals are nonzero and have opposite signs. Their mean square is exact. -/
private theorem mean_squared_residual :
    uniformMean Finset.univ (fun b => (smoothed b - 3 - linear b) ^ 2) = 1 / 576 := by
  rw [uniformMean, show (Finset.univ : Finset Bool) = {false, true} by decide]
  norm_num [smoothed, linear]

example :
    ‖scalarPhase (-3) • phaseState smoothed - phaseState linear‖ ≤ 1 / 12 := by
  have hResidual : uniformMean Finset.univ (fun b => (smoothed b - 3 - linear b)^2) ≤
      1 / (144 * (1 : ℝ)^2) := by
    rw [mean_squared_residual]
    norm_num
  simpa only [one_mul] using
    phase_aligned_error_le_twelfth smoothed linear 1 3 (by norm_num) hResidual

example : scalarPhase (-3) • phaseState (fun b => 3 + linear b) = phaseState linear := by
  rw [← phaseState_add_const]
  congr 1
  funext b
  ring

example : ‖phaseState smoothed‖ = 1 := norm_phaseState _

example {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (embed : EuclideanSpace ℂ Bool →ₗᵢ[ℂ] K) (actual : K)
    (hUnit : ‖actual‖ = 1)
    (hBlock : ‖embed.toContinuousLinearMap.adjoint actual - phaseState smoothed‖ ≤ 1 / 288) :
    ‖scalarPhase (-3) • actual - embed (phaseState linear)‖ ≤ 1 / 6 := by
  have hResidual : uniformMean Finset.univ (fun b => (smoothed b - 3 - linear b)^2) ≤
      1 / (144 * (1 : ℝ)^2) := by
    rw [mean_squared_residual]
    norm_num
  simpa only [one_mul] using
    implemented_phase_error_le_sixth embed actual smoothed linear 1 3 hUnit (by norm_num)
      hResidual (by simpa only [one_mul] using hBlock)

end QatlibTests.GevreyGrad19PhaseLinearization
