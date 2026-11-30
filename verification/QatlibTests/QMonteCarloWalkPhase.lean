/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QMonteCarlo22.MainResults.WalkPhaseConcentration
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-!
# Two-outcome Monte Carlo walk

Two equally likely outcomes have distinct payoffs. A rational unit complex
number gives two distinct eigenspaces of the corresponding walk. The examples
apply the phase API using that diagonalization.
-/

open scoped BigOperators
open Qatlib.Papers.QMonteCarlo22.MainResults.Eigenphase
open Qatlib.Papers.QMonteCarlo22.MainResults.WalkPhaseConcentration

namespace QatlibTests.QMonteCarloWalkPhase

/-- The two outcomes have equal probability. -/
private noncomputable def p : Fin 2 → ℝ := fun _ => 1 / 2

/-- One outcome pays zero and the other has a small positive payoff. -/
private noncomputable def y : Fin 2 → ℝ := ![0, 128 / 4095]

/-- The lower-half-plane eigenvalue of the two-outcome walk. -/
private noncomputable def u : ℂ := (4095 - 128 * Complex.I) / 4097

/-- The chosen rational complex number lies on the unit circle. -/
private theorem norm_u : ‖u‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) (by norm_num : (0 : ℝ) ≤ 1), Complex.sq_norm]
  norm_num [u, Complex.normSq_div, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]

/-- The second outcome's rotation is the square of the chosen eigenvalue. -/
private theorem rotation_eq :
    (1 - Complex.I * (y 1 : ℂ)) / (1 + Complex.I * (y 1 : ℂ)) = u ^ 2 := by
  apply (div_eq_iff (one_add_I_mul_ne_zero (y 1))).2
  apply Complex.ext <;> norm_num [y, u, pow_two, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]

/-- The isometric eigencoordinates are a phase shift followed by a Hadamard transform. -/
private noncomputable def repr : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) := by
  let c : ℂ := (Real.sqrt (1 / 2) : ℝ)
  have hc : c ^ 2 = 1 / 2 := by
    change (↑(Real.sqrt (1 / 2)) : ℂ) ^ 2 = 1 / 2
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu : u ≠ 0 := by
    intro h
    have hnorm := norm_u
    simp [h] at hnorm
  refine
    { toLinearEquiv :=
        { toFun := fun x => WithLp.toLp 2 ![c * (x 0 + u * x 1), c * (x 0 - u * x 1)]
          invFun := fun x => WithLp.toLp 2 ![c * (x 0 + x 1), u⁻¹ * c * (x 0 - x 1)]
          left_inv := ?_
          right_inv := ?_
          map_add' := ?_
          map_smul' := ?_ }
      norm_map' := ?_ }
  · intro x z
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [PiLp.add_apply] <;> ring
  · intro a x
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [PiLp.smul_apply] <;> ring
  · intro x
    apply PiLp.ext
    intro i
    fin_cases i
    · change c * (c * (x 0 + u * x 1) + c * (x 0 - u * x 1)) = x 0
      linear_combination (2 * x 0) * hc
    · change u⁻¹ * c * (c * (x 0 + u * x 1) - c * (x 0 - u * x 1)) = x 1
      have h := inv_mul_cancel₀ hu
      linear_combination (2 * (u⁻¹ * u) * x 1) * hc + x 1 * h
  · intro x
    apply PiLp.ext
    intro i
    have h := mul_inv_cancel₀ hu
    fin_cases i
    · change c * (c * (x 0 + x 1) + u * (u⁻¹ * c * (x 0 - x 1))) = x 0
      linear_combination (2 * x 0) * hc + c ^ 2 * (x 0 - x 1) * h
    · change c * (c * (x 0 + x 1) - u * (u⁻¹ * c * (x 0 - x 1))) = x 1
      linear_combination (2 * x 1) * hc - c ^ 2 * (x 0 - x 1) * h
  · intro x
    have hnorm : ‖c‖ ^ 2 = 1 / 2 := by
      change ‖(Real.sqrt (1 / 2) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    change ‖WithLp.toLp 2 ![c * (x 0 + u * x 1), c * (x 0 - u * x 1)]‖ = ‖x‖
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, mul_pow, hnorm]
    congr 1
    have h := parallelogram_law_with_norm ℂ (x 0) (u * x 1)
    rw [norm_mul, norm_u, one_mul] at h
    linarith

/-- The walk eigenvalues are opposite points on the unit circle. -/
private noncomputable def eigenvalue : Fin 2 → ℂ := ![u, -u]

/-- The phases are principal arguments of the two explicit eigenvalues. -/
private noncomputable def phase (j : Fin 2) : ℝ := (eigenvalue j).arg

/-- The phase exponentials give the eigenvalues used in the diagonalization. -/
private theorem phaseCoeff_phase (j : Fin 2) : phaseCoeff (phase j) = eigenvalue j := by
  have h : ‖eigenvalue j‖ = 1 := by
    fin_cases j <;> simp [eigenvalue, norm_u]
  simpa [h, phase, phaseCoeff, mul_comm] using Complex.norm_mul_exp_arg_mul_I (eigenvalue j)

/-- The uniform reflection exchanges the two components after the payoff rotation. -/
private noncomputable def spectrum : WalkSpectrum (J := Fin 2) p y where
  repr := repr
  phase := phase
  diagonalizes z j := by
    have hwalk0 : walkU p y z 0 = u ^ 2 * z 1 := by
      unfold walkU Qatlib.Papers.QMonteCarlo22.MainResults.Eigenphase.refl
      simp only [Fin.sum_univ_two]
      norm_num [p]
      unfold roty
      rw [rotation_eq]
      norm_num [y]
      ring
    have hwalk1 : walkU p y z 1 = z 0 := by
      unfold walkU Qatlib.Papers.QMonteCarlo22.MainResults.Eigenphase.refl
      simp only [Fin.sum_univ_two]
      norm_num [p]
      unfold roty
      norm_num [y]
      ring
    rw [phaseCoeff_phase]
    fin_cases j
    · simp [repr, payoffState, ket, p, eigenvalue, hwalk0, hwalk1]
      ring
    · simp [repr, payoffState, ket, p, eigenvalue, hwalk0, hwalk1]
      ring

/-- The two-outcome law is nonnegative. -/
private theorem prob_nonneg (j : Fin 2) : 0 ≤ p j := by norm_num [p]

/-- The two-outcome law has total mass one. -/
private theorem prob_sum : ∑ j, p j = 1 := by norm_num [p, Fin.sum_univ_two]

/-- The payoff mean is strictly positive. -/
private theorem mean_value : mean p y = 64 / 4095 := by norm_num [mean, p, y, Fin.sum_univ_two]

/-- The payoff second moment comes from the nonzero outcome. -/
private theorem second_moment_value : secondMoment p y = (128 / 4095 : ℝ) ^ 2 / 2 := by
  norm_num [secondMoment, p, y, Fin.sum_univ_two]

/-- The mean is nonzero for the inverse-filter results. -/
private theorem mean_ne_zero : mean p y ≠ 0 := by rw [mean_value]; norm_num

/-- Both phases are in the principal range. -/
private theorem principal (j : Fin 2) : |spectrum.phase j| ≤ Real.pi :=
  Complex.abs_arg_le_pi (eigenvalue j)

/-- Neither eigenvalue is one because its imaginary part is nonzero. -/
private theorem hav_ne_zero (j : Fin 2) : hav (spectrum.phase j) ≠ 0 := by
  intro h
  have hz := normSq_one_sub_phaseCoeff (spectrum.phase j)
  rw [h, mul_zero, Complex.normSq_eq_zero, sub_eq_zero] at hz
  change (1 : ℂ) = phaseCoeff (phase j) at hz
  rw [phaseCoeff_phase] at hz
  have him := congrArg Complex.im hz
  fin_cases j <;> norm_num [eigenvalue, u, Complex.div_im, Complex.mul_im] at him

/-- The second-moment scale is within the small-payoff regime. -/
private theorem scale_small : Real.sqrt (secondMoment p y) ≤ 1 / 16 := by
  rw [second_moment_value, Real.sqrt_le_iff]
  norm_num

example : thetaExp (tiltedCoords spectrum) spectrum.phase hav =
    (64 / 4095 : ℝ) ^ 2 / (1 + (128 / 4095 : ℝ) ^ 2 / 2) := by
  simpa only [mean_value, second_moment_value] using
    tilted_haversine_expectation spectrum prob_nonneg prob_sum

example : thetaExp (startCoords spectrum) spectrum.phase (fun θ => (hav θ)⁻¹) =
    (1 + (128 / 4095 : ℝ) ^ 2 / 2) / (64 / 4095 : ℝ) ^ 2 := by
  simpa only [mean_value, second_moment_value] using
    start_inverse_haversine_expectation spectrum prob_nonneg prob_sum mean_ne_zero hav_ne_zero

example : ∑ j, juProb (startCoords spectrum) j *
    (1 - (hOf (Real.sqrt (secondMoment p y)) (mean p y) spectrum.phase j)⁻¹) ^ 2
      ≤ (128 / 4095 : ℝ) ^ 2 / 2 := by
  simpa only [← second_moment_value] using
    start_reciprocal_height_moment spectrum prob_nonneg prob_sum mean_ne_zero hav_ne_zero

example :
    let s := Real.sqrt (secondMoment p y)
    (∑ j ∈ Finset.univ.filter (fun j => ¬ hOf s (mean p y) spectrum.phase j ∈
      Set.Icc (1 / (1 + 3 * s)) (1 / (1 - 3 * s))), juProb (startCoords spectrum) j) ≤ 2 / 9 := by
  have hCs : 3 * Real.sqrt (secondMoment p y) < 1 := by linarith [scale_small]
  simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using
    start_height_tail spectrum prob_nonneg prob_sum mean_ne_zero hav_ne_zero 3 (by norm_num) hCs

example : (∑ j ∈ Finset.univ.filter (fun j =>
      ¬ ((13 / 16 : ℝ) * 2 * |mean p y| ≤ |spectrum.phase j| ∧
        |spectrum.phase j| ≤ (5 / 4 : ℝ) * 2 * |mean p y|)), juProb (startCoords spectrum) j)
    ≤ 2 / 9 := by
  simpa using start_phase_tail spectrum 1 (by norm_num) prob_nonneg prob_sum
    mean_ne_zero principal hav_ne_zero (by simpa using scale_small)

/-- Exact phase readout is coupled diagonally to the ideal phase law. -/
private noncomputable def exactCoupling (a : Fin 2 × Fin 2) : ℝ :=
  if a.1 = a.2 then juProb (startCoords spectrum) a.1 else 0

example : (∑ a ∈ Finset.univ.filter (fun a : Fin 2 × Fin 2 =>
      ¬ (|spectrum.phase a.2| ≤ (71 / 50 : ℝ) * (1 / 128) ↔
        |mean p y| ≤ (1 / 128) / 2)), exactCoupling a) ≤ 1 / 3 := by
  apply threshold_readout_failure_le spectrum prob_nonneg prob_sum
    mean_ne_zero principal hav_ne_zero scale_small spectrum.phase exactCoupling
  · intro a
    unfold exactCoupling
    split <;> simp [juProb]
  · intro j
    fin_cases j <;> simp [exactCoupling]
  · norm_num
  · right
    rw [mean_value, abs_of_pos (by norm_num)]
    norm_num
  · have hz : (∑ a ∈ Finset.univ.filter (fun a : Fin 2 × Fin 2 =>
        (1 / 128 : ℝ) / 6 < |spectrum.phase a.1 - spectrum.phase a.2|),
        exactCoupling a) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      by_cases he : a.1 = a.2
      · have h := (Finset.mem_filter.mp ha).2
        rw [he, sub_self, abs_zero] at h
        norm_num at h
      · simp [exactCoupling, he]
    rw [hz]
    norm_num

end QatlibTests.QMonteCarloWalkPhase
