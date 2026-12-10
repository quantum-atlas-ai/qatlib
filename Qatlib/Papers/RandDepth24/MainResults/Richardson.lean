/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Richardson extrapolation for sampled expectation values

[RandDepth24], Sections 5–6, use Lagrange weights evaluated at zero to
cancel the low-degree terms of the finite-step expansion. The same
weight norm bounds the propagation of a uniform error at the nodes.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Polynomial

namespace Qatlib.Papers.RandDepth24.MainResults

variable {J : Type*} [DecidableEq J]

/-- Evaluation at zero of the Lagrange basis associated with one sample node. -/
noncomputable def richWeight (nodes : Finset J) (step : J → ℝ) (j : J) : ℝ :=
  (Lagrange.basis nodes step j).eval 0

/-- The signed classical combination of the input node values. -/
noncomputable def richEstimate (nodes : Finset J) (step sample : J → ℝ) : ℝ :=
  ∑ j ∈ nodes, richWeight nodes step j * sample j

/-- Sum of the magnitudes of the extrapolation weights. -/
noncomputable def richWeightNorm (nodes : Finset J) (step : J → ℝ) : ℝ :=
  ∑ j ∈ nodes, |richWeight nodes step j|

/-- The weights have the product form used by the paper's estimator. -/
theorem rich_weight_formula (nodes : Finset J) (step : J → ℝ) (j : J)
    (hstep : ∀ k ∈ nodes, step k ≠ 0) :
    richWeight nodes step j = ∏ k ∈ nodes.erase j, (1 - step j / step k)⁻¹ := by
  rw [richWeight, Lagrange.basis, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro k hk
  have hn := hstep k (Finset.mem_of_mem_erase hk)
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
  rw [show 1 - step j / step k = (step j - step k) / (-step k) by
    apply (eq_div_iff (neg_ne_zero.mpr hn)).2
    field_simp
    ring]
  rw [inv_div, div_eq_mul_inv, mul_comm]

/-- When the node values are evaluations of a polynomial of degree
below the node count, the Richardson estimate recovers its constant. -/
theorem rich_estimate_exact (nodes : Finset J) (step : J → ℝ) (p : ℝ[X])
    (hstep : Set.InjOn step nodes) (hdegree : p.degree < nodes.card) :
    richEstimate nodes step (fun j => p.eval (step j)) = p.eval 0 := by
  have hp := Lagrange.eq_interpolate hstep hdegree
  have he := congrArg (eval 0) hp
  rw [Lagrange.interpolate_apply, eval_finsetSum] at he
  simpa only [richEstimate, richWeight, eval_mul, eval_C, mul_comm] using he.symm

/-- A uniform error in the values supplied to the signed estimator
is amplified by at most the absolute weight sum. -/
theorem rich_estimate_error (nodes : Finset J) (step sample reference : J → ℝ) (δ : ℝ)
    (h : ∀ j ∈ nodes, |sample j - reference j| ≤ δ) :
    |richEstimate nodes step sample - richEstimate nodes step reference| ≤
      richWeightNorm nodes step * δ := by
  rw [richEstimate, richEstimate, ← Finset.sum_sub_distrib, richWeightNorm, Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ nodes, |richWeight nodes step j * sample j - richWeight nodes step j * reference j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

/-- Simultaneous node errors and truncation errors contribute additively
to the zero-step estimate, each with the same absolute weight multiplier. -/
theorem rich_polynomial_error (nodes : Finset J) (step sample mean : J → ℝ)
    (p : ℝ[X]) (hstep : Set.InjOn step nodes) (hdegree : p.degree < nodes.card)
    (sampleError truncationError : ℝ)
    (hsample : ∀ j ∈ nodes, |sample j - mean j| ≤ sampleError)
    (htruncation : ∀ j ∈ nodes, |mean j - p.eval (step j)| ≤ truncationError) :
    |richEstimate nodes step sample - p.eval 0| ≤
      richWeightNorm nodes step * (sampleError + truncationError) := by
  rw [← rich_estimate_exact nodes step p hstep hdegree]
  apply rich_estimate_error
  intro j hj
  calc
    _ = |(sample j - mean j) + (mean j - p.eval (step j))| := by congr 1; ring
    _ ≤ |sample j - mean j| + |mean j - p.eval (step j)| := abs_add_le _ _
    _ ≤ _ := add_le_add (hsample j hj) (htruncation j hj)

end Qatlib.Papers.RandDepth24.MainResults
