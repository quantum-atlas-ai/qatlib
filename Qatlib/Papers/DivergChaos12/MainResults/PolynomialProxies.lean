/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial divergence on undamped quantum orbits

For the matrix traces in Equations (17) and (18) of [KowalewskaKudlaszyk2012],
the second-order proxy is pointwise three halves of the first on idempotent
states. Equation (15) propagates the same initial projection on two unitary
orbits. The scaling also holds for the complex frequency coefficients of any
common finite sampling window.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix ComplexOrder

namespace Qatlib.Papers.DivergChaos12.MainResults

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear trace proxy printed in Equation (17). -/
noncomputable def linearProxy (P Q : Matrix ι ι ℂ) : ℂ :=
  (P * (P - Q)).trace

/-- The second-order trace proxy printed in Equation (18). -/
noncomputable def quadraticProxy (P Q : Matrix ι ι ℂ) : ℂ :=
  (P * (P - (1 / 2 : ℂ) • ((P - 1) * (P - 1)) - Q +
    (1 / 2 : ℂ) • ((Q - 1) * (Q - 1)))).trace

/-- Subtracting the identity and squaring an idempotent gives its complement. -/
theorem projection_shift_mul_self (P : Matrix ι ι ℂ) (hP : P * P = P) :
    (P - 1) * (P - 1) = 1 - P := by
  simp [Matrix.sub_mul, Matrix.mul_sub, hP]

/-- The quadratic proxy equals three halves of the linear proxy on every pair of idempotents. -/
theorem quadratic_proxy_eq_three_halves_linear (P Q : Matrix ι ι ℂ)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    quadraticProxy P Q = (3 / 2 : ℂ) * linearProxy P Q := by
  have hcoeff : P - (1 / 2 : ℂ) • (1 - P) - Q + (1 / 2 : ℂ) • (1 - Q) =
      (3 / 2 : ℂ) • (P - Q) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [quadraticProxy, projection_shift_mul_self P hP, projection_shift_mul_self Q hQ,
    hcoeff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, linearProxy]

/-- Equation (15) at pulse count `n`, given the fixed one-pulse unitary and initial projector. -/
noncomputable def pulseOrbit (U P : Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  U ^ n * P * (U ^ n)ᴴ

/-- A power of a matrix with adjoint left inverse retains that property. -/
private theorem power_adjoint_mul_self (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (n : ℕ) :
    (U ^ n)ᴴ * U ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [pow_succ, Matrix.conjTranspose_mul]
      calc
        _ = Uᴴ * ((U ^ n)ᴴ * U ^ n) * U := by simp only [mul_assoc]
        _ = 1 := by rw [ih, mul_one, hU]

/-- The product of two matrices with adjoints as left inverses retains that property. -/
private theorem product_adjoint_mul_self (U V : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Vᴴ * (Uᴴ * U) * V := by simp only [mul_assoc]
    _ = 1 := by simp [hU, hV]

/-- The undamped orbit of a projection stays idempotent at every pulse count. -/
theorem pulse_orbit_idempotent (U P : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (hP : P * P = P) (n : ℕ) : pulseOrbit U P n * pulseOrbit U P n = pulseOrbit U P n := by
  unfold pulseOrbit
  calc
    _ = U ^ n * (P * (((U ^ n)ᴴ * U ^ n) * P)) * (U ^ n)ᴴ := by
      simp only [mul_assoc]
    _ = U ^ n * P * (U ^ n)ᴴ := by rw [power_adjoint_mul_self U hU n, one_mul, hP]

/-- The unperturbed and perturbed words of Equations (11)–(15) share the same
initial projection and free-evolution step. The quadratic trace proxy is three halves
of the linear proxy at every pulse count. -/
theorem common_pulse_orbit_scaling (F K Kp P : Matrix ι ι ℂ)
    (hF : Fᴴ * F = 1) (hK : Kᴴ * K = 1) (hKp : Kpᴴ * Kp = 1)
    (hP : P * P = P) (n : ℕ) :
    quadraticProxy (pulseOrbit (F * K) P n) (pulseOrbit (F * Kp) P n) =
      (3 / 2 : ℂ) * linearProxy (pulseOrbit (F * K) P n) (pulseOrbit (F * Kp) P n) :=
  quadratic_proxy_eq_three_halves_linear _ _
    (pulse_orbit_idempotent _ _ (product_adjoint_mul_self F K hF hK) hP n)
    (pulse_orbit_idempotent _ _ (product_adjoint_mul_self F Kp hF hKp) hP n)

/-- The real linear proxy lies between zero and one for a trace-one projection
against a Hermitian projection. -/
theorem linear_proxy_range (P Q : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : P * P = P) (htr : P.trace = 1) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    0 ≤ (linearProxy P Q).re ∧ (linearProxy P Q).re ≤ 1 := by
  have hQpos : Q.PosSemidef := by
    simpa only [hQ.eq, hQQ] using Matrix.posSemidef_conjTranspose_mul_self Q
  have hCompl : (1 - Q).PosSemidef := by
    have heq : (1 - Q : Matrix ι ι ℂ)ᴴ = 1 - Q := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.eq]
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
    rw [heq, ← neg_sub Q 1, neg_mul_neg, projection_shift_mul_self Q hQQ] at h
    exact h
  have trace_compress (R : Matrix ι ι ℂ) (hR : R.PosSemidef) :
      0 ≤ (P * R).trace.re := by
    have h := (hR.mul_mul_conjTranspose_same P).trace_nonneg
    rw [Matrix.trace_mul_comm (P * R) Pᴴ, hP.eq, ← mul_assoc, hPP] at h
    exact (RCLike.nonneg_iff.mp h).1
  constructor
  · have hn := trace_compress (1 - Q) hCompl
    simpa only [linearProxy, Matrix.mul_sub, mul_one, hPP] using hn
  · rw [linearProxy, Matrix.mul_sub, hPP, Matrix.trace_sub, htr, Complex.sub_re,
      Complex.one_re]
    exact sub_le_self _ (trace_compress Q hQpos)

/-- The real quadratic proxy lies between zero and three halves for normalized projections. -/
theorem quadratic_proxy_range (P Q : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : P * P = P) (htr : P.trace = 1) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    0 ≤ (quadraticProxy P Q).re ∧ (quadraticProxy P Q).re ≤ 3 / 2 := by
  have hl := linear_proxy_range P Q hP hPP htr hQ hQQ
  have hco : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  rw [quadratic_proxy_eq_three_halves_linear P Q hPP hQQ, hco, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · exact mul_nonneg (by norm_num) hl.1
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hl.2 (by norm_num : (0 : ℝ) ≤ 3 / 2)

/-- Unitary conjugation preserves Hermiticity of the initial projection. -/
private theorem pulse_orbit_hermitian (U P : Matrix ι ι ℂ) (hP : P.IsHermitian) (n : ℕ) :
    (pulseOrbit U P n).IsHermitian := by
  change (U ^ n * P * (U ^ n)ᴴ)ᴴ = _
  simp only [pulseOrbit, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hP.eq, mul_assoc]

/-- Pulse evolution preserves the initial trace by cyclicity. -/
private theorem pulse_orbit_trace (U P : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (n : ℕ) :
    (pulseOrbit U P n).trace = P.trace := by
  rw [pulseOrbit, Matrix.trace_mul_comm (U ^ n * P) (U ^ n)ᴴ, ← mul_assoc,
    power_adjoint_mul_self U hU n, one_mul]

/-- Every normalized source orbit has real quadratic proxy between zero and three halves,
regardless of pulse count or the values of the free and kick unitaries. -/
theorem common_pulse_orbit_range (F K Kp P : Matrix ι ι ℂ)
    (hF : Fᴴ * F = 1) (hK : Kᴴ * K = 1) (hKp : Kpᴴ * Kp = 1)
    (hP : P.IsHermitian) (hPP : P * P = P) (htr : P.trace = 1) (n : ℕ) :
    0 ≤ (quadraticProxy (pulseOrbit (F * K) P n) (pulseOrbit (F * Kp) P n)).re ∧
    (quadraticProxy (pulseOrbit (F * K) P n) (pulseOrbit (F * Kp) P n)).re ≤ 3 / 2 := by
  have hU := product_adjoint_mul_self F K hF hK
  have hUp := product_adjoint_mul_self F Kp hF hKp
  exact quadratic_proxy_range _ _
    (pulse_orbit_hermitian _ _ hP n) (pulse_orbit_idempotent _ _ hU hPP n)
    ((pulse_orbit_trace _ _ hU n).trans htr)
    (pulse_orbit_hermitian _ _ hP n) (pulse_orbit_idempotent _ _ hUp hPP n)

/-- For a fixed set of pulse indices and the same complex frequency weights in both
signals, the squared Fourier amplitude of the quadratic proxy scales by nine quarters. -/
theorem common_pulse_window_power {κ : Type*} [Fintype κ] (index : κ → ℕ) (weight : κ → ℂ)
    (F K Kp P : Matrix ι ι ℂ) (hF : Fᴴ * F = 1) (hK : Kᴴ * K = 1) (hKp : Kpᴴ * Kp = 1)
    (hP : P * P = P) :
    Complex.normSq (∑ k, weight k *
      quadraticProxy (pulseOrbit (F * K) P (index k)) (pulseOrbit (F * Kp) P (index k))) =
    (9 / 4 : ℝ) * Complex.normSq (∑ k, weight k *
      linearProxy (pulseOrbit (F * K) P (index k)) (pulseOrbit (F * Kp) P (index k))) := by
  have hcoeff : (∑ k, weight k *
      quadraticProxy (pulseOrbit (F * K) P (index k)) (pulseOrbit (F * Kp) P (index k))) =
      (3 / 2 : ℂ) * ∑ k, weight k *
        linearProxy (pulseOrbit (F * K) P (index k)) (pulseOrbit (F * Kp) P (index k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [common_pulse_orbit_scaling F K Kp P hF hK hKp hP]
    ring
  rw [hcoeff, Complex.normSq_mul]
  have hco : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  rw [hco, Complex.normSq_ofReal]
  norm_num

end Qatlib.Papers.DivergChaos12.MainResults
