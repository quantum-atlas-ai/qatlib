/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.RealFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The main-text QITE equation and the sign of the real fit

Equation (5) of [QImagTime19] uses a complex right side and a
first-order approximation to the filter. Equations (8)–(14) use real
coefficients and the displacement from a normalized finite step.
For Hermitian generators the real normal equations ignore any real
multiple of the current state in the target displacement. The sign of
Eq. (5) agrees with the objective. Reversing that target would agree
with the printed sign in Eq. (13).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FitDirection

open Matrix RealFit

variable {I J : Type*} [Fintype I]

/-- The right side of Eq. (5) at a positive squared normalization c. -/
def mainRhs (P : J → Matrix I I ℂ) (ψ : State I) (H : Matrix I I ℂ) (c : ℝ)
    (i : J) : ℂ :=
  -Complex.I / (Real.sqrt c : ℂ) * inner ℂ ψ (act ((P i)ᴴ * H) ψ)

/-- First-order change from the nonunitary filter, allowing a real
parallel term from normalization. -/
def firstOrder (ψ : State I) (H : Matrix I I ℂ) (c r : ℝ) : State I :=
  (r : ℂ) • ψ - ((Real.sqrt c : ℂ)⁻¹) • act H ψ

/-- The difference quotient of the normalized finite step in Eq. (8). -/
def displacement [DecidableEq I] (ψ : State I) (H : Matrix I I ℂ) (τ : ℝ) : State I :=
  ((τ : ℂ)⁻¹) • (imaginaryStep H τ ψ - ψ)

/-- A Hermitian generator has a real expectation on the input state. -/
theorem generator_real {A : Matrix I I ℂ} (h : A.IsHermitian) (ψ : State I) :
    (inner ℂ (act A ψ) ψ).im = 0 := by
  have hs : inner ℂ (act A ψ) ψ = inner ℂ ψ (act A ψ) := by
    rw [FilterIdentity.move, h.eq]
  have hc : star (inner ℂ (act A ψ) ψ) = inner ℂ (act A ψ) ψ :=
    (inner_conj_symm _ _).trans hs.symm
  have h' := congrArg Complex.im hc
  change -(inner ℂ (act A ψ) ψ).im = (inner ℂ (act A ψ) ψ).im at h'
  linarith

/-- The first-order target gives twice the real part of the right side
of Eq. (5). The parallel correction r cancels exactly. -/
theorem first_order_rhs (P : J → Matrix I I ℂ) (ψ : State I)
    (H : Matrix I I ℂ) (c r : ℝ) {i : J} (hi : (P i).IsHermitian) :
    rhs P ψ (firstOrder ψ H c r) i = 2 * (mainRhs P ψ H c i).re := by
  rw [mainRhs, act_mul, ← FilterIdentity.move]
  simp only [rhs, firstOrder, inner_sub_right, inner_smul_right,
    div_eq_mul_inv, ← Complex.ofReal_inv]
  simp [Complex.mul_re, Complex.mul_im, generator_real hi]

/-- Negating the displacement negates b. -/
theorem rhs_neg (P : J → Matrix I I ℂ) (ψ Δ : State I) :
    rhs P ψ (-Δ) = -rhs P ψ Δ := by
  funext i
  simp [rhs]

variable [Fintype J]

/-- The generator assembled from real coefficients as in Eqs. (4) and (7). -/
def generator (P : J → Matrix I I ℂ) (a : J → ℝ) : Matrix I I ℂ :=
  ∑ i, (a i : ℂ) • P i

omit [Fintype I] in
/-- The assembled generator is Hermitian whenever each input generator is. -/
theorem generator_hermitian {P : J → Matrix I I ℂ} (hp : ∀ i, (P i).IsHermitian)
    (a : J → ℝ) : (generator P a).IsHermitian := by
  rw [Matrix.IsHermitian, generator, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [(hp i).eq]

/-- The fitted displacement is exactly minus i times the full generator
applied to the physical input. -/
theorem synthesis_eq (P : J → Matrix I I ℂ) (ψ : State I) (a : J → ℝ) :
    synthesis P ψ a = (-Complex.I) • act (generator P a) ψ := by
  change ∑ i, a i • direction P ψ i = _
  apply (EuclideanSpace.equiv I ℂ).injective
  simp only [map_sum, map_smul, direction, act, generator, ContinuousLinearEquiv.apply_symm_apply,
    Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Complex.coe_smul, smul_comm]
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- Symmetrizing Eq. (5) on real coefficients amounts to taking twice
the real part of its left side. -/
theorem system_action (P : J → Matrix I I ℂ) (ψ : State I) (a : J → ℝ) (i : J) :
    (system P ψ *ᵥ a) i =
      2 * ((gram P ψ *ᵥ (fun j => (a j : ℂ))) i).re := by
  simp only [system, Matrix.mulVec, Matrix.of_apply, dotProduct, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Finset.mul_sum,
    mul_assoc]

/-- A real solution of the full complex Eq. (5), when one exists,
minimizes the first-order objective with any real normalization correction. -/
theorem main_fit {P : J → Matrix I I ℂ} (hp : ∀ i, (P i).IsHermitian) (ψ : State I)
    (H : Matrix I I ℂ) (c r : ℝ) {a : J → ℝ}
    (h : gram P ψ *ᵥ (fun j => (a j : ℂ)) = mainRhs P ψ H c) :
    ∀ b, loss P ψ (firstOrder ψ H c r) a ≤ loss P ψ (firstOrder ψ H c r) b := by
  apply (minimizer_iff _ _ _ _).mpr
  funext i
  rw [system_action, h, first_order_rhs _ _ _ _ _ (hp i)]

/-- The printed equation instead fits the negative of Eq. (8)'s displacement. -/
theorem reversed_fit (P : J → Matrix I I ℂ) (ψ Δ : State I) (a : J → ℝ) :
    system P ψ *ᵥ a = -rhs P ψ Δ ↔
      ∀ b, loss P ψ (-Δ) a ≤ loss P ψ (-Δ) b := by
  rw [minimizer_iff, rhs_neg]

/-- The wrong sign cannot minimize the given objective unless b vanishes. -/
theorem printed_minimum_iff (P : J → Matrix I I ℂ) (ψ Δ : State I) {a : J → ℝ}
    (h : system P ψ *ᵥ a = -rhs P ψ Δ) :
    (∀ b, loss P ψ Δ a ≤ loss P ψ Δ b) ↔ rhs P ψ Δ = 0 := by
  rw [minimizer_iff, h]
  constructor
  · intro he
    funext i
    have ht := congrFun he i
    simp only [Pi.neg_apply, Pi.zero_apply] at ht ⊢
    linarith
  · intro h₀
    rw [h₀,neg_zero]

/-- Reversing a printed solution strictly decreases the actual squared
loss whenever the linear term is nonzero. -/
theorem strict_improvement (P : J → Matrix I I ℂ) (ψ Δ : State I) {a : J → ℝ}
    (h : system P ψ *ᵥ a = -rhs P ψ Δ) (hne : rhs P ψ Δ ≠ 0) :
    loss P ψ Δ (-a) < loss P ψ Δ a := by
  have hm := (minimizer_iff P ψ Δ (-a)).mpr (by
    rw [Matrix.mulVec_neg, h, neg_neg])
  exact lt_of_not_ge fun hu =>
    hne ((printed_minimum_iff _ _ _ h).mp fun b => hu.trans (hm b))

/-- For the identity Hamiltonian a family of Hermitian generators
containing the identity has no real solution of the unsymmetrized
complex Eq. (5), even though the real fit has a minimizer. -/
theorem complex_system_boundary [DecidableEq I] {P : J → Matrix I I ℂ}
    (hp : ∀ i, (P i).IsHermitian) {i : J} (hi : P i = 1)
    {ψ : State I} (hψ : ‖ψ‖ = 1) {c : ℝ} (hc : 0 < c) (a : J → ℝ) :
    gram P ψ *ᵥ (fun j => (a j : ℂ)) ≠ mainRhs P ψ 1 c := by
  intro h
  have hz (j : J) : (gram P ψ i j).im = 0 := by
    simp only [RealFit.gram, Matrix.of_apply, hi, act_one]
    rw [← (hp j).eq, ← FilterIdentity.move]
    exact generator_real (hp j) _
  have he := congrArg Complex.im (congrFun h i)
  simp only [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, hz, mul_zero, zero_mul,
    add_zero, Finset.sum_const_zero] at he
  rw [mainRhs, hi, Matrix.conjTranspose_one, Matrix.one_mul, act_one,
    inner_self_eq_norm_sq_to_K, hψ] at he
  simp [div_eq_mul_inv, ← Complex.ofReal_inv, (Real.sqrt_pos.mpr hc).ne'] at he

end Qatlib.Papers.QImagTime19.MainResults.FitDirection
