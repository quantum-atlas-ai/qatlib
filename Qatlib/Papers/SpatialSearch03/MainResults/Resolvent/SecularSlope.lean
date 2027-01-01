/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FineSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Secular derivatives for positive and negative non-pole eigenvalues

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ x E : ℝ} {w i : V n d}

/-- The normalized squared reciprocal sum in the derivative of (26). -/
def slope (γ : ℝ) (n d : ℕ) [NeZero n] (E : ℝ) :=
  ((n : ℝ)^d)⁻¹ * ∑ m : V n d, (γ * energy m - E)⁻¹ ^ 2

/-- Differentiation is valid at every point outside the finite pole set. -/
theorem slope_derivative (hp : ∀ m : V n d, γ * energy m ≠ E) :
    HasDerivAt (secular γ n d) (slope γ n d E) E := by
  have ht : ∀ m ∈ (univ : Finset (V n d)), HasDerivAt
      (fun y : ℝ => (γ * energy m - y)⁻¹) ((γ * energy m - E)⁻¹ ^ 2) E := by
    intro m _
    have hs : HasDerivAt (fun y : ℝ => γ * energy m - y) (-1) E := by
      rw [← zero_sub]
      exact (hasDerivAt_const (x := E) (c := γ * energy m)).sub (hasDerivAt_id E)
    have h := hs.inv (sub_ne_zero.mpr (hp m))
    rw [neg_neg, div_eq_mul_inv, one_mul, ← inv_pow] at h
    exact h
  exact (HasDerivAt.fun_sum (u := (univ : Finset (V n d))) ht).const_mul _

/-- The zero-mode overlap is the inverse of N E² F′(E). -/
theorem mass_slope (hp : ∀ m : V n d, γ * energy m ≠ level γ w i) :
    (n : ℝ)^d * level γ w i ^ 2 * slope γ n d (level γ w i) * mass γ w i = 1 := by
  rw [slope,mul_mul_mul_comm,mul_inv_cancel₀
    (volume_pos n d).ne',one_mul,mul_sum,sum_mul,← share_sum γ w i]
  refine sum_congr rfl fun m _ => ?_
  rw [share_formula γ w i m (hp m), div_eq_mul_inv, mul_pow]

/-- Extract the zero-mode pole from the normalized derivative. -/
theorem slope_split (hg : 0 < γ) (hn : x ≠ 0) :
    (n:ℝ)^d * (γ*x)^2 * slope γ n d (γ*x) = 1 + x^2 * outerSlope n d x := by
  have ht (m : V n d) :
      (γ*x)^2 * (γ * energy m - γ*x)⁻¹ ^ 2 = x^2 * (energy m - x)⁻¹ ^ 2 := by
    rw [← mul_sub, mul_inv, mul_pow, mul_pow]
    field_simp
  rw [slope,mul_mul_mul_comm,mul_inv_cancel₀
    (volume_pos n d).ne',one_mul,mul_sum]
  simp_rw [ht]
  rw [← add_sum_erase _ _ (mem_univ 0),energy_zero,zero_sub,inv_neg,neg_sq,
    ← mul_pow,mul_inv_cancel₀ hn,one_pow,← mul_sum]
  rfl

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
