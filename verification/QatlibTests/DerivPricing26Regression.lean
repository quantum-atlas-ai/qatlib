/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DerivPricing26.CirHyperbolic
import Qatlib.Papers.DerivPricing26.DensityLoading
import Qatlib.Papers.DerivPricing26.HistoryBarrier
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Derivative pricing regression

Exercise the discrete barrier lower bound, a perturbed two-point density, and the CIR
characteristic-function bound at a nonzero frequency through the public interfaces.
-/

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Papers.DerivPricing26.HistoryBarrier
open Qatlib.Papers.DerivPricing26.DensityLoading
open Qatlib.Papers.DerivPricing26.CirHyperbolic

example :
    (binaryHistoryDensity true - binaryHistoryDensity false).traceNorm / 2 = 0 ∧
    (1 / 8 : ℝ) < |binaryBarrierPrice true - binaryBarrierPrice false| := by
  obtain ⟨_, _, htrace, htrue, hfalse⟩ := binary_history_barrier_gap
  exact ⟨htrace, by rw [htrue, hfalse]; norm_num⟩

example :
    ∃ c : ℝ, 0 < c ∧ c ≤ max |(5 / 8 : ℝ) - binaryBarrierPrice false|
      |(5 / 8 : ℝ) - binaryBarrierPrice true| := by
  obtain ⟨c, hc, h⟩ := binary_history_pricing_lower_bound
  exact ⟨c, hc, h (fun _ => 5 / 8)⟩

/-- The square-root error on two unequal grid weights, one perturbed by `1/16`. -/
private theorem grid_error (i : Fin 2) :
    |Real.sqrt (![1 / 4, 1] i) - (![1 / 2, 15 / 16] i)| ≤ (1 / 16 : ℝ) := by
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  fin_cases i <;> norm_num [hs]

example :
    ‖(WithLp.toLp 2 (fun i => Real.sqrt (![1 / 4, 1] i)) : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![1 / 2, 15 / 16]‖ ≤ Real.sqrt 2 / 16 := by
  simpa [div_eq_mul_inv] using
    sampled_amplitude_error ![1 / 4, 1] ![1 / 2, 15 / 16] (by norm_num) grid_error

example :
    (1 / 2 : ℝ) * (∑ i : Fin 2,
      |(![1 / 4, 1] i : ℝ) / (5 / 4) - (![1 / 2, 15 / 16] i : ℝ) ^ 2 / (289 / 256)|)
      ≤ 3 / 10 := by
  have h := (normalized_density_tv_le ![1 / 4, 1] ![1 / 2, 15 / 16]
    (by norm_num) (by norm_num) (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) grid_error
    (by norm_num [Fin.sum_univ_two])).2
  have hp : (∑ i : Fin 2, (![1 / 4, 1] i : ℝ)) = 5 / 4 := by norm_num [Fin.sum_univ_two]
  have hh : (∑ i : Fin 2, (![1 / 2, 15 / 16] i : ℝ) ^ 2) = 289 / 256 := by
    norm_num [Fin.sum_univ_two]
  rw [hp, hh] at h
  convert h using 1
  norm_num

example :
    let γ := (1 - 2 * Complex.I) ^ ((1 / 2 : ℝ) : ℂ)
    ‖γ / Complex.sinh (γ * 2)‖ ≤ Real.sqrt 2 / 2 := by
  simpa using cir_sinh_ratio_le 1 1 2 (by norm_num) (by norm_num) 1

#print axioms binary_history_barrier_gap
#print axioms binary_history_pricing_lower_bound
#print axioms sampled_amplitude_error
#print axioms normalized_density_tv_le
#print axioms cir_sinh_ratio_le
