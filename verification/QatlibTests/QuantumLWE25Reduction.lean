/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumLWE25.MainResults.LweToPhase.EdcpFourierReadout
import Qatlib.Papers.QuantumLWE25.MainResults.LweToPhase.EdcpGaussianAmplitude
import Qatlib.Papers.QuantumLWE25.MainResults.StateDistance.NormalizedTraceBound

/-!
# Concrete consumers of the Gaussian LWE reduction lemmas

The fixtures use nonzero noise, a nonzero Fourier displacement over a
three-element register, and distinct pure states with positive separation.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Qatlib.Papers.QuantumLWE25.MainResults
open Qatlib.Papers.QuantumLWE25.MainResults (gaussianWeight traceDistance)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic (fourierScale)
open scoped BigOperators

example :
    gaussianWeight 2 1 * gaussianWeight 3 ‖(!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) +
      (1 : ℝ) • !₂[1, 2]‖ =
      Real.exp (-(Real.pi * (25 / 9 - ((-44 : ℝ) / 29) ^ 2 / (6 / Real.sqrt 29) ^ 2))) *
        gaussianWeight (6 / Real.sqrt 29) (1 - (-44 / 29)) := by
  have h := (edcp_gaussian_amplitude_factorization
    (!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) !₂[1, 2]
    (α := 2) (b := 3) (by norm_num) (by norm_num)).2 1
  norm_num [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply',
    Fin.sum_univ_two] at h ⊢
  exact h

example :
    4 ≤ ‖(!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) + (-1 : ℝ) • !₂[0, 1]‖ := by
  apply edcp_shifted_norm_ge_tail_radius _ _ (J := 1) (E := 1) (L := 5)
  · norm_num
  · norm_num
  · norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · norm_num
  · norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)

example :
    (∑ j, BornProb (edcpFourierRegister (Uniform (ZMod 3))
      (fun _ : Fin 1 => 1) (fun _ => 2) (fun _ => 1)) j) = (3 : ℝ)⁻¹ := by
  simpa [Fintype.card_fun] using (edcp_fourier_uniform_readout (Uniform (ZMod 3))
    (fun _ : Fin 1 => 1) (fun _ => 2) (fun _ => 1)
    (normalized_uniform Fintype.card_pos)).2

example :
    positiveModularFourier (edcpFourierRegister (Uniform (ZMod 3))
      (fun _ : Fin 1 => 1) (fun _ => 2) (fun _ => 1)) 1 =
      (fourierScale (Fin 1 → ZMod 3) * ZMod.stdAddChar (1 : ZMod 3)) *
        positiveModularFourier (Uniform (ZMod 3)) 0 := by
  have h : (1 : ZMod 3) + 2 = 0 := by decide
  simpa only [Fin.sum_univ_one, one_mul, h] using edcp_fourier_translates_envelope
    (Uniform (ZMod 3))
    (fun _ : Fin 1 => 1) (fun _ => 2) (fun _ => 1)
    (normalized_uniform Fintype.card_pos) 1

example :
    traceDistance
      (outerProduct (WithLp.ofLp (NormedSpace.normalize
        (!₂[2, 0] : EuclideanSpace ℂ (Fin 2)))))
      (outerProduct (WithLp.ofLp (NormedSpace.normalize
        (!₂[2, 1 / 2] : EuclideanSpace ℂ (Fin 2))))) ≤ 1 / 2 := by
  have hx : 2 ≤ ‖(!₂[2, 0] : EuclideanSpace ℂ (Fin 2))‖ := by
    norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hy : (!₂[2, 1 / 2] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h
    have h₀ := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 0) h
    norm_num at h₀
  have hxy : ‖(!₂[2, 0] : EuclideanSpace ℂ (Fin 2)) -
      (!₂[2, 1 / 2] : EuclideanSpace ℂ (Fin 2))‖ ≤ 1 / 2 := by
    norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_div]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simpa only [show (2 : ℝ) * (1 / 2) / 2 = 1 / 2 by norm_num] using
    trace_distance_normalize_le _ _ (by norm_num) hx hy hxy

#print axioms edcp_gaussian_amplitude_factorization
#print axioms edcp_shifted_norm_ge_tail_radius
#print axioms edcp_fourier_uniform_readout
#print axioms edcp_fourier_translates_envelope
#print axioms trace_distance_normalize_le
