/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.MettsChain
public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.OmittedLast

/-!
# The two imaginary times in the QMETTS description

The prose on p. 5 of arXiv:1901.07653v3 says to evolve to time β.
Equations (64)–(65) and the procedure on p. 13 use β/2. We test
the literal full-time rule on a two-level system, including an
equal-superposition input. We also exhibit the distinction between
invariance of the sampling law and convergence to that law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.MettsTemperature

open Matrix FilterScale MettsColumns MettsChain
open QLanczosBound.StationaryExample QLanczosBound.OmittedLast

/-- The full-time filter is the QMETTS filter at twice the inverse temperature. -/
theorem full_time {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (β : ℝ) {B : ℕ → Matrix ι ι ℂ}
    (hB : ∀ k, B k ∈ unitaryGroup ι ℂ) (k : ℕ) (A : Matrix ι ι ℂ) :
    ∑ i, (run H (2 * β) B k i : ℂ) *
      inner ℂ (imaginaryStep H β (vector (B k) i))
        (act A (imaginaryStep H β (vector (B k) i))) = thermal H (2 * β) A := by
  simpa only [sample, mul_div_cancel_left₀ β (two_ne_zero : (2 : ℝ) ≠ 0)] using
    gibbs hH (2 * β) hB k A

/-- The diagonal filter acts on each basis vector without mixing the labels. -/
theorem filter_entry (β : ℝ) (i j : Bool) :
    filterOp levels β i j = (if i then (Real.exp (-β) : ℂ) else 1) *
      (1 : Matrix Bool Bool ℂ) i j := by
  have h := action β (vector 1 j) i
  rw [← vector_mul, mul_one] at h
  exact h

/-- The Gibbs energy of the two-level Hamiltonian with energies zero and one. -/
theorem gibbs_energy (β : ℝ) :
    thermal levels β levels = ((Real.exp (-β) / (Real.exp (-β) + 1) : ℝ) : ℂ) := by
  have hm (i j : Bool) : levels i j = if i = j then (if i then 1 else 0) else 0 := by
    simp [levels, diagonal_apply]
  simp [thermal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, filter_entry, hm]

/-- A normalized input with equal populations has the Gibbs energy for
inverse temperature 2τ after ideal filtering for time τ. -/
theorem equal_populations (τ : ℝ) {ψ : State Bool} (hψ : ‖ψ‖ = 1)
    (he : ‖ψ true‖ = ‖ψ false‖) :
    (hamCLM levels).rayleighQuotient (imaginaryStep levels τ ψ) =
      (thermal levels (2 * τ) levels).re := by
  have hp : 0 < ‖ψ false‖ := by
    have hn := congrArg (fun t : ℝ => t ^ 2) hψ
    simp [EuclideanSpace.norm_sq_eq, he] at hn
    nlinarith [norm_nonneg (ψ false)]
  have hn : (‖act (filterOp levels τ) ψ‖ : ℂ)⁻¹ ≠ 0 := by
    have hw := weight_pos levels τ hψ
    apply inv_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    intro h
    simp [weight, h] at hw
  change (hamCLM levels).rayleighQuotient (normalize (act (filterOp levels τ) ψ)) = _
  rw [normalize, ContinuousLinearMap.rayleigh_smul _ _ hn, quotient, action, action,
    gibbs_energy, Complex.ofReal_re, show -(2 * τ) = -τ + -τ by ring, Real.exp_add]
  have ht := Real.exp_pos (-τ)
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, he]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- At every positive inverse temperature the literal full-time equilibrium
energy is strictly smaller than the requested thermal energy. -/
theorem strict {β : ℝ} (hβ : 0 < β) :
    (thermal levels (2 * β) levels).re < (thermal levels β levels).re := by
  rw [gibbs_energy, gibbs_energy, Complex.ofReal_re, Complex.ofReal_re,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_lt_exp.mpr (show -(2 * β) < -β by linarith)]

/-- A single product input already distinguishes the two instructions.
The half-time instruction has the requested Gibbs energy. The literal
full-time instruction fails at every positive inverse temperature. -/
theorem beta_counterexample {β : ℝ} (hβ : 0 < β) :
    ‖start‖ = 1 ∧ levels.IsHermitian ∧
    (hamCLM levels).rayleighQuotient (imaginaryStep levels (β / 2) start) =
      (thermal levels β levels).re ∧
    (hamCLM levels).rayleighQuotient (imaginaryStep levels β start) <
      (thermal levels β levels).re := by
  have he : ‖start true‖ = ‖start false‖ := rfl
  refine ⟨unit_start, hermitian_levels, ?_, ?_⟩
  · rw [equal_populations _ unit_start he, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  · rw [equal_populations _ unit_start he]
    exact strict hβ

/-- At β = log 2 the two rules give exactly 1/3 and 1/5 on the same input. -/
theorem log_two :
    (thermal levels (Real.log 2) levels).re = 1 / 3 ∧
    (hamCLM levels).rayleighQuotient (imaginaryStep levels (Real.log 2 / 2) start) = 1 / 3 ∧
    (hamCLM levels).rayleighQuotient (imaginaryStep levels (Real.log 2) start) = 1 / 5 := by
  have hc := (beta_counterexample (Real.log_pos (show (1 : ℝ) < 2 by norm_num))).2.2.1
  rw [hc, equal_populations _ unit_start (by rfl), gibbs_energy, gibbs_energy,
    Complex.ofReal_re, Complex.ofReal_re, show -(2 * Real.log 2) = -Real.log 2 + -Real.log 2 by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Repeated measurement in the energy basis gives an identity kernel.
A deterministic start in this basis need never acquire the Gibbs law. -/
theorem fixed_basis (β : ℝ) (i j : Bool) :
    transition levels β 1 1 i j = if i = j then 1 else 0 := by
  have hu := (unitaryGroup Bool ℂ).one_mem
  have ho (x y : Bool) (h : x ≠ y) : transition levels β 1 1 x y = 0 := by
    have hj := joint levels β hu 1 x y
    rw [Matrix.conjTranspose_one, one_mul, mul_one, filter_entry, Matrix.one_apply,
      ite_eq_right (Ne.symm h), mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hj
    exact (mul_eq_zero.mp hj).resolve_left (mass_pos _ _ hu _).ne'
  have hs := stochastic levels β hu hu i
  cases i <;> cases j <;> simp_all

/-- The invariant law assigns positive probability to an outcome that
a fixed-basis run from the ground label never reaches in one step. -/
theorem frozen_start (β : ℝ) :
    transition levels β 1 1 false true = 0 ∧ 0 < law levels β 1 true :=
  ⟨by simp [fixed_basis], law_pos hermitian_levels β (unitaryGroup Bool ℂ).one_mem true⟩

end Qatlib.Papers.QImagTime19.MainResults.MettsTemperature
