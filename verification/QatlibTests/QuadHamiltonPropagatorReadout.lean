/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuadHamilton24.MainResults.OscillatorPropagator
import Qatlib.Papers.QuadHamilton24.MainResults.RiccatiReadout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Hamiltonian propagator and Riccati readout regressions

The oscillator has distinct frequencies two and three at nonzero time. The readout
examples have a nonzero affine shift, a perturbed signal and two distinct history entries.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.QuadHamiltonPropagatorReadout

open Qatlib.Papers.QuadHamilton24
open Qatlib.Papers.QuadHamilton24.MainResults
open scoped Matrix Matrix.Norms.L2Operator

/-- Two distinct nonzero oscillator frequencies. -/
private def frequencies : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]

example :
    NormedSpace.exp ((1 : ℝ) •
      ((Jblock : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) * Qblock (frequencies * frequencies))) =
      Matrix.fromBlocks (oscillatorCos frequencies 1) (frequencies⁻¹ * oscillatorSin frequencies 1)
        (-(frequencies * oscillatorSin frequencies 1)) (oscillatorCos frequencies 1) := by
  apply oscillator_exp_eq _ frequencies _ rfl
  norm_num [frequencies, Matrix.det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]

/-- One complex signal coordinate with its Euclidean norm. -/
private def signal (a : ℂ) : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ => a)

/-- Combine the signal and the last coordinate in the Euclidean direct sum. -/
private def point (a b : ℂ) : WithLp 2 (EuclideanSpace ℂ (Fin 1) × ℂ) :=
  WithLp.toLp 2 (signal a, b)

/-- In one complex dimension the Euclidean norm is the complex modulus. -/
private theorem norm_signal (a : ℂ) : ‖signal a‖ = ‖a‖ := by
  simp [EuclideanSpace.norm_eq, signal]

/-- The squared norm of the two-coordinate state is the sum of squared moduli. -/
private theorem norm_point_sq (a b : ℂ) : ‖point a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (fun r : ℝ => r ^ 2 + ‖b‖ ^ 2) (norm_signal a)

example :
    let u := (point 2 1 + point 0 1).fst
    let uhat := (point (2 + Complex.I / 4) 1 + point 0 1).fst
    uhat ≠ 0 ∧ ‖‖u‖⁻¹ • u - ‖uhat‖⁻¹ • uhat‖ ≤ 5 / 8 := by
  dsimp only
  have hy : (point 2 1 + point 0 1).snd⁻¹ • (point 2 1 + point 0 1).fst = signal 1 := by
    ext i
    change ((1 + 1 : ℂ)⁻¹ * (2 + 0)) = 1
    norm_num
  have hu : (point 2 1 + point 0 1).fst = signal 2 := by
    ext i
    change (2 + 0 : ℂ) = 2
    norm_num
  have hc : 1 + ‖(point 2 1 + point 0 1).snd⁻¹ • (point 2 1 + point 0 1).fst‖⁻¹ +
      ‖(point 2 1 + point 0 1).fst‖⁻¹ = (5 / 2 : ℝ) := by
    rw [hy, hu]
    norm_num [norm_signal, Complex.norm_ofNat]
  have hb : 2 * (1 / 8 : ℝ) * (1 + ‖(point 2 1 + point 0 1).snd⁻¹ •
      (point 2 1 + point 0 1).fst‖⁻¹ + ‖(point 2 1 + point 0 1).fst‖⁻¹) = 5 / 8 := by
    rw [hc]
    norm_num
  rw [← hb]
  refine riccati_projected_state_error (point 2 1) (point (2 + Complex.I / 4) 1) (point 0 1)
    (1 / 8) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [norm_point_sq]
  · intro h
    have h' := congrArg (fun x : EuclideanSpace ℂ (Fin 1) => x 0) h
    norm_num [point, signal] at h'
  · change (1 + 1 : ℂ) ≠ 0
    norm_num
  · have hd : point 2 1 - point (2 + Complex.I / 4) 1 = point (-(Complex.I / 4)) 0 := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · apply PiLp.ext
        intro i
        change (2 : ℂ) - (2 + Complex.I / 4) = -(Complex.I / 4)
        ring
      · change (1 : ℂ) - 1 = 0
        simp
    have hx : (2 : ℝ) ≤ ‖point 2 1‖ := by
      apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
      norm_num [norm_point_sq, Complex.norm_ofNat]
    rw [hd]
    have hδ : ‖point (-(Complex.I / 4)) 0‖ ≤ (1 / 4 : ℝ) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      norm_num [norm_point_sq, norm_div, Complex.norm_ofNat]
    exact hδ.trans (by linarith)
  · rw [hc]
    norm_num

example :
    1 / (100 * ((3 : ℝ) ^ 2 / ‖signal 2‖ ^ 2)) ≤
      riccatiHistorySuccess ![point 3 1, point 1 2] (point 2 1) := by
  apply riccati_history_success_lower_bound (by decide : 0 < 2)
  · intro h
    have h' := congrArg (fun x : EuclideanSpace ℂ (Fin 1) => x 0) h
    norm_num [signal] at h'
  · norm_num [norm_signal, Complex.norm_ofNat]
  · intro j
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    fin_cases j <;> norm_num [norm_point_sq, Complex.norm_ofNat]
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [norm_point_sq, Complex.norm_ofNat]
  · change ‖signal 2 - signal 2‖ ≤ ‖signal 2‖ / 2
    simp [norm_signal]

end QatlibTests.QuadHamiltonPropagatorReadout
