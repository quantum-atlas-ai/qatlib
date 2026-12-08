/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabBounds06.MainResults.SharpNorm

@[expose] public section

/-!
# Projection derivative and complementary inverse

Differentiating the eigenprojection identities expresses its velocity in
terms of the complementary resolvent. The two off-diagonal blocks control
the norm of this velocity and yield a solution of the commutator equation
used in [AharonovEtAl2007Adiabatic], Claim 3.9.
-/

set_option autoImplicit false
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
open Qatlib.Papers.AdiabBounds06.MainResults (IsProj isProj_norm_le_one
  mul_orthCompl commutator norm_le_of_offdiag_blocks)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

variable {n : ℕ}

/-- The complementary resolvent determines the derivative of an
isolated eigenprojection. A scalar part of the Hamiltonian derivative
has no effect on the formula. -/
theorem projection_derivative_of_complementary_inverse
    (A P : ℝ → Matrix (Fin n) (Fin n) ℂ) (B Pdot R : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (s : ℝ)
    (hA : HasDerivAt A (B - c • 1) s) (hP : HasDerivAt P Pdot s)
    (hIdem : ∀ᶠ u in 𝓝 s, P u * P u = P u)
    (hAP : ∀ᶠ u in 𝓝 s, A u * P u = 0)
    (hPA : ∀ᶠ u in 𝓝 s, P u * A u = 0)
    (hAR : A s * R = 1 - P s) (hRA : R * A s = 1 - P s)
    (hPR : P s * R = 0) (hRP : R * P s = 0) :
    Pdot = -(R * B * P s + P s * B * R) := by
  have hdiffL : (B - c • 1) * P s + A s * Pdot = 0 :=
    (hA.fun_mul hP).unique ((hasDerivAt_const s 0).congr_of_eventuallyEq hAP)
  have hdiffR : Pdot * A s + P s * (B - c • 1) = 0 :=
    (hP.fun_mul hA).unique ((hasDerivAt_const s 0).congr_of_eventuallyEq hPA)
  have hIdot : Pdot * P s + P s * Pdot = Pdot :=
    (hP.fun_mul hP).unique (hP.congr_of_eventuallyEq hIdem)
  have hL : (1 - P s) * Pdot = -(R * B * P s) := by
    have h := congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ => R * Z) hdiffL
    have hExp : R * ((B - c • 1) * P s + A s * Pdot) =
        R * B * P s - c • (R * P s) + (R * A s) * Pdot := by
      rw [sub_mul, Matrix.smul_mul, one_mul, mul_add, mul_sub, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    rw [hExp, hRA, hRP, smul_zero, sub_zero, mul_zero] at h
    calc
      _ = (R * B * P s + (1 - P s) * Pdot) - R * B * P s := by abel
      _ = _ := by rw [h, zero_sub]
  have hR : Pdot * (1 - P s) = -(P s * B * R) := by
    have h := congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ => Z * R) hdiffR
    have hExp : (Pdot * A s + P s * (B - c • 1)) * R =
        Pdot * (A s * R) + (P s * B * R - c • (P s * R)) := by
      rw [mul_sub, Matrix.mul_smul, mul_one, add_mul, sub_mul, Matrix.smul_mul,
        Matrix.mul_assoc Pdot]
    rw [hExp, hAR, hPR, smul_zero, sub_zero, zero_mul] at h
    calc
      _ = (Pdot * (1 - P s) + P s * B * R) - P s * B * R := by abel
      _ = _ := by rw [h, zero_sub]
  calc
    Pdot = Pdot + Pdot - (Pdot * P s + P s * Pdot) := by rw [hIdot]; abel
    _ = (1 - P s) * Pdot + Pdot * (1 - P s) := by noncomm_ring
    _ = _ := by rw [hL, hR]; abel

/-- The sum of the complementary off-diagonal blocks has norm at most
the resolvent bound times the norm of its input. -/
theorem complementary_offdiag_norm_le
    (P R Y : Matrix (Fin n) (Fin n) ℂ) (hP : IsProj P)
    (hPR : P * R = 0) (hRP : R * P = 0) (r : ℝ) (hr : ‖R‖ ≤ r) :
    ‖R * Y * P + P * Y * R‖ ≤ r * ‖Y‖ := by
  let Q := 1 - P
  have hPQ : P * Q = 0 := (mul_orthCompl hP).1
  have hQP : Q * P = 0 := (mul_orthCompl hP).2
  have hQR : Q * R = R := by dsimp only [Q]; rw [sub_mul, one_mul, hPR, sub_zero]
  have hRQ : R * Q = R := by dsimp only [Q]; rw [mul_sub, mul_one, hRP, sub_zero]
  have hPP := hP.1
  let Z := R * Y * P + P * Y * R
  have hPZP : P * Z * P = 0 := by
    calc
      P * Z * P = (P * R) * Y * (P * P) + (P * P) * Y * (R * P) := by
        dsimp only [Z]
        noncomm_ring
      _ = 0 := by simp only [hPR, hRP, zero_mul, mul_zero, add_zero]
  have hQZQ : Q * Z * Q = 0 := by
    calc
      Q * Z * Q = (Q * R) * Y * (P * Q) + (Q * P) * Y * (R * Q) := by
        dsimp only [Z]
        noncomm_ring
      _ = 0 := by simp only [hPQ, hQP, zero_mul, mul_zero, add_zero]
  have hPZQ : P * Z * Q = P * Y * R := by
    calc
      P * Z * Q = (P * R) * Y * (P * Q) + (P * P) * Y * (R * Q) := by
        dsimp only [Z]
        noncomm_ring
      _ = _ := by rw [hPR, hPQ, hPP, hRQ, zero_mul, zero_mul, zero_add]
  have hQZP : Q * Z * P = R * Y * P := by
    calc
      Q * Z * P = (Q * R) * Y * (P * P) + (Q * P) * Y * (R * P) := by
        dsimp only [Z]
        noncomm_ring
      _ = _ := by rw [hQR, hPP, hQP, hRP, zero_mul, zero_mul, add_zero]
  have hp := isProj_norm_le_one hP
  have hPL : ‖P * Y‖ ≤ ‖Y‖ :=
    (norm_mul_le P Y).trans (mul_le_of_le_one_left (norm_nonneg Y) hp)
  have hRL : ‖R * Y‖ ≤ r * ‖Y‖ :=
    (norm_mul_le R Y).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg Y))
  have hRight : ‖P * Z * Q‖ ≤ r * ‖Y‖ := by
    rw [hPZQ, mul_comm r]
    exact (norm_mul_le (P * Y) R).trans (mul_le_mul hPL hr (norm_nonneg _) (norm_nonneg _))
  have hLeft : ‖Q * Z * P‖ ≤ r * ‖Y‖ := by
    rw [hQZP]
    exact (norm_mul_le (R * Y) P).trans
      ((mul_le_of_le_one_right (norm_nonneg (R * Y)) hp).trans hRL)
  exact norm_le_of_offdiag_blocks hP hPZP hQZQ (r * ‖Y‖) hRight hLeft

/-- The complementary off-diagonal solution obeys the adiabatic
commutator equation, invariant under a scalar shift of the Hamiltonian. -/
theorem complementary_commutator_solution
    (A P R V : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (hAP : A * P = 0) (hPA : P * A = 0)
    (hAR : A * R = 1 - P) (hRA : R * A = 1 - P) :
    commutator (A + c • 1) (R * V * P + P * V * R) = commutator V P := by
  let X := R * V * P + P * V * R
  change (A + c • 1) * X - X * (A + c • 1) = V * P - P * V
  have hAX : A * X = (1 - P) * V * P := by
    calc
      A * X = (A * R) * V * P + (A * P) * V * R := by dsimp only [X]; noncomm_ring
      _ = _ := by rw [hAR, hAP]; simp
  have hXA : X * A = P * V * (1 - P) := by
    calc
      X * A = R * V * (P * A) + P * V * (R * A) := by dsimp only [X]; noncomm_ring
      _ = _ := by rw [hPA, hRA]; simp
  calc
    _ = A * X - X * A := by
      rw [add_mul A (c • 1) X, mul_add X A (c • 1),
        Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
      abel
    _ = _ := by rw [hAX, hXA]; noncomm_ring

end Qatlib.Papers.AdiabEquiv04.MainResults
