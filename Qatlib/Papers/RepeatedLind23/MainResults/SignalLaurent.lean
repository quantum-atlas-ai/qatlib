/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.LiftedWalk

@[expose] public section

/-!
# Clearing the negative powers of the walk phase

The phase polynomial is displaced by n powers and divided by one plus
the Taylor remainder allowance. It is bounded on the whole unit circle
and has degree at most 2n.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Polynomial
open scoped ComplexConjugate
open Qatlib.Concepts.QspSimulation.Achievability

/-- The polynomial equal to z times the real part of z on the unit circle. -/
def cosine : ℂ[X] := C ((2 : ℂ)⁻¹) * (X ^ 2 + 1)

/-- The displaced Taylor polynomial before normalization. -/
def displaced (t : ℝ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range n,
    C (exponentialTaylorCoefficient t j) * (X ^ (n-j) * cosine ^ j)

/-- A normalized polynomial with no negative powers. -/
def phase (t : ℝ) (n : ℕ) : ℂ[X] :=
  C (((1 + exponentialTaylorError t n : ℝ) : ℂ)⁻¹) * displaced t n

/-- On the unit circle the real coordinate can be read from the two walk powers. -/
theorem cosine_eval {z : ℂ} (hz : ‖z‖ = 1) : cosine.eval z = z * (z.re : ℂ) := by
  have h : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  rw [cosine,eval_mul,eval_C,eval_add,eval_pow,eval_X,eval_one]
  have he : (z.re : ℂ) = (z + conj z) / 2 := by
    apply Complex.ext <;> simp
  rw [he]
  linear_combination -h / 2

/-- The displaced phase evaluates to a scalar walk power times the Taylor approximation. -/
theorem displaced_eval (t : ℝ) (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (displaced t n).eval z = z^n * (exponentialTaylorPolynomial t n).eval (z.re : ℂ) := by
  rw [displaced,eval_finsetSum,exponentialTaylorPolynomial_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : z^(n-j) * z^j = z^n := by
    rw [← pow_add,Nat.sub_add_cancel (Finset.mem_range.mp hj).le]
  rw [eval_mul,eval_C,eval_mul,eval_pow,eval_X,eval_pow,cosine_eval hz,mul_pow,
    ← mul_assoc (z^(n-j)),h]
  ring

/-- The common degree bound includes the phase displacement. -/
theorem phase_degree (t : ℝ) (n : ℕ) : (phase t n).natDegree ≤ 2*n := by
  have h : cosine.natDegree ≤ 2 := by
    unfold cosine
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans ?_)
    simp
  unfold phase displaced
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_X_pow,natDegree_pow]
  have h' := Nat.mul_le_mul_left j h
  have hj' := Finset.mem_range.mp hj
  omega

/-- Dividing by one plus the truncation error makes the polynomial a contraction
on the unit circle, including the endpoints of the real signal interval. -/
theorem phase_bound (t : ℝ) (n : ℕ) (hn : 2 * |t| ≤ (n : ℝ)+1)
    (z : ℂ) (hz : ‖z‖ = 1) : ‖(phase t n).eval z‖ ≤ 1 := by
  have hx : z.re ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)
  have ht := exponentialTaylorPolynomial_error_le t n hn hx
  have h₁ : ‖Complex.exp (-Complex.I * (t : ℂ) * (z.re : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have h₂ := norm_le_norm_sub_add (exponentialTaylorPolynomial t n |>.eval (z.re : ℂ))
    (Complex.exp (-Complex.I * (t : ℂ) * (z.re : ℂ)))
  have hp := exponentialTaylorError_nonneg t n
  rw [phase,eval_mul,eval_C,displaced_eval t n hz,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1 + exponentialTaylorError t n),
    norm_mul,norm_pow,hz,one_pow,one_mul,inv_mul_le_iff₀ (by positivity),mul_one]
  linarith

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
