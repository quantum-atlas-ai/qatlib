/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.SpectralResponse
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-step energy sensitivity under a changed coupling

Section V C.e of arXiv:2412.04554v2 discusses a perturbed Hamiltonian.
We test the interpretation comparing two separate DB-QITE runs at
the same fixed step. Both start from the same two-qubit state and
strictly lower their own energies. The final energies can differ by
more than twice the perturbation norm. For expectations on a common
state and exact minima see `LocalEnergy`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.Calibration

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Change only the energy of the address `11` in the two-qubit register. -/
def levels (band : ℝ) : Fin 4 → ℝ := ![0, 1, 2, band]

/-- The equal superposition of addresses `00` and `11`. -/
def input : Fin 4 → ℂ := ![(Real.sqrt 2 : ℂ)⁻¹, 0, 0, (Real.sqrt 2 : ℂ)⁻¹]

/-- One common rotation duration for all coupling values. -/
def step : ℝ := (Real.pi / 2) ^ 2

private theorem masses :
    weight input 0 = 1 / 2 ∧ weight input 1 = 0 ∧
      weight input 2 = 0 ∧ weight input 3 = 1 / 2 := by
  have h : Complex.normSq ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      inv_pow, sq_abs, Real.sq_sqrt (by norm_num), one_div]
  simp [input, weight, h]

/-- The common input has total probability one. -/
theorem input_state : IsState input := by
  change ∑ i, weight input i = 1
  obtain ⟨h0,h1,h2,h3⟩ := masses
  norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]

private theorem chip (band : ℝ) :
    charFun (levels band) input (-(Real.pi / 2)) =
      (1 + Complex.exp (((-(Real.pi / 2 * band) : ℝ) : ℂ) * Complex.I)) / 2 := by
  have h := iterated_deriv_char_fun (levels band) input 0 (-(Real.pi / 2))
  simp only [iteratedDeriv_zero, pow_zero, mul_one] at h
  obtain ⟨h0,h1,h2,h3⟩ := masses
  rw [h]
  norm_num [Fin.sum_univ_succ, h0, h1, h2, h3, levels]
  rw [mul_comm Complex.I (band : ℂ), ← mul_assoc]
  ring

private theorem gain (u : ℝ) :
    Complex.normSq (1 + (Complex.I - 1) *
      ((1 + Complex.exp (((-u : ℝ) : ℂ) * Complex.I)) / 2)) = 1 + Real.sin u := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.mul_re,
    Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  nlinarith [Real.sin_sq_add_cos_sq u]

/-- Exact final energy for this whole one-parameter family of Hamiltonians. -/
theorem energy_after (band : ℝ) :
    expectedEnergy (levels band) (dbqiteNext (levels band) step input) =
      band * (1 - Real.sin (Real.pi / 2 * band)) / 2 := by
  let v := dbqiteNext (levels band) step input
  obtain ⟨h0,h1,h2,h3⟩ := masses
  have hg : weight v 0 = (1 + Real.sin (Real.pi / 2 * band)) / 2 := by
    have hp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    unfold v
    rw [weight_dbqiteNext _ input_state, h0, spectralResponse, step,
      Real.sqrt_sq (by positivity), chip, hp, show levels band 0 = 0 from rfl,
      mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, gain]
    ring
  have hm (i : Fin 4) (hi : weight input i = 0) : weight v i = 0 := by
    unfold v
    rw [weight_dbqiteNext _ input_state, hi, zero_mul]
  have hu : ∑ i, weight v i = 1 := dbqiteNext_isState (levels band) input_state step
  norm_num [Fin.sum_univ_succ, hm _ h1, hm _ h2, hg] at hu
  have hh : weight v 3 = (1 - Real.sin (Real.pi / 2 * band)) / 2 := by linarith
  change expectedEnergy (levels band) v = _
  norm_num [expectedEnergy, Fin.sum_univ_succ, levels, hm _ h1, hm _ h2, hh]
  ring

private theorem distance :
    ‖diagHam (levels (25 / 3)) - diagHam (levels 9)‖ = 2 / 3 := by
  rw [diagHam, diagHam, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  let f := fun i => (levels (25 / 3) i : ℂ) - (levels 9 i : ℂ)
  have h (i : Fin 4) : ‖f i‖ = |levels (25 / 3) i - levels 9 i| := by
    rw [show f i = ((levels (25 / 3) i - levels 9 i : ℝ) : ℂ) by rw [Complex.ofReal_sub],
      Complex.norm_real, Real.norm_eq_abs]
  change ‖f‖ = _
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [h]
    fin_cases i <;> norm_num [levels]
  · refine le_trans ?_ (norm_le_pi_norm f 3)
    rw [h]
    norm_num [levels]

/-- The finite-step interpretation fails even for two strict cooling steps.
Both Hamiltonians are diagonal on two qubits and retain the same spectral gap. -/
theorem separate_run_counterexample :
    let a := levels (25 / 3)
    let b := levels 9
    let E (f : Fin 4 → ℝ) := expectedEnergy f (dbqiteNext f step input)
    IsState input ∧ 0 < step ∧ E a = 25 / 12 ∧ E b = 0 ∧
    E a < expectedEnergy a input ∧ E b < expectedEnergy b input ∧
    ‖diagHam a - diagHam b‖ = 2 / 3 ∧
    2 * ‖diagHam a - diagHam b‖ < |E a - E b| := by
  have ha : Real.sin (Real.pi / 2 * (25 / 3)) = 1 / 2 := by
    rw [show Real.pi / 2 * (25 / 3) = Real.pi / 6 + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_pi_div_six]
  have hb : Real.sin (Real.pi / 2 * 9) = 1 := by
    rw [show Real.pi / 2 * 9 = Real.pi / 2 + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_pi_div_two]
  obtain ⟨h0,h1,h2,h3⟩ := masses
  refine ⟨input_state, by unfold step; positivity, ?_⟩
  simp only [energy_after, ha, hb, distance]
  norm_num [expectedEnergy, Fin.sum_univ_succ, levels, h0, h1, h2, h3]

end Qatlib.Papers.ImagDBrak24.MainResults.Calibration
