/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block operator norm and perturbed dissipative steps

[AnOnwuntaYang2024Dissipative], Lemmas 6 and 7, in
[arXiv:2410.13189v2](https://arxiv.org/abs/2410.13189v2).
The block norm bound follows from a weighted Cauchy–Schwarz inequality
on each row and then the column sum bound. For a dissipative evolution
step, a local perturbation of size `a exp(-a)/2` preserves exponential
contraction with exponent `-a/2`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open WithLp

namespace Qatlib.Papers.FastFwdDissip24

variable {𝕜 I J E F : Type*} [NontriviallyNormedField 𝕜] [Fintype J]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- Assemble the given blocks into an operator on the Euclidean sums of
the input and output normed spaces. -/
def blockOperator (B : I → J → E →L[𝕜] F) :
    PiLp 2 (fun _ : J => E) →L[𝕜] PiLp 2 (fun _ : I => F) where
  toFun x := toLp 2 (fun i => ∑ j, B i j (x j))
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp [Finset.sum_add_distrib]
  map_smul' a x := by
    apply PiLp.ext
    intro i
    simp [Finset.smul_sum]
  cont := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fun_prop

/-- The `i`-th output is the sum of the blocks in row `i` applied
to the corresponding input coordinates. -/
theorem block_operator_apply (B : I → J → E →L[𝕜] F)
    (x : PiLp 2 (fun _ : J => E)) (i : I) :
    blockOperator B x i = ∑ j, B i j (x j) := rfl

/-- The squared norm of one output coordinate is bounded by the row mass
times the block-norm-weighted sum of the squared input norms. -/
private theorem block_row_sq_le (B : I → J → E →L[𝕜] F)
    (x : PiLp 2 (fun _ : J => E)) (i : I) :
    ‖blockOperator B x i‖ ^ 2 ≤ (∑ j, ‖B i j‖) * ∑ j, ‖B i j‖ * ‖x j‖ ^ 2 := by
  rw [block_operator_apply]
  have hnorm : ‖∑ j, B i j (x j)‖ ≤ ∑ j, ‖B i j‖ * ‖x j‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => (B i j).le_opNorm (x j)
  have hp : 0 ≤ ∑ j, ‖B i j‖ * ‖x j‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ((sq_le_sq₀ (norm_nonneg _) hp).mpr hnorm).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun j _ => norm_nonneg (B i j))
    (fun j _ => mul_nonneg (norm_nonneg (B i j)) (sq_nonneg _))
    (fun j _ => le_of_eq (by ring : (‖B i j‖ * ‖x j‖) ^ 2 =
      ‖B i j‖ * (‖B i j‖ * ‖x j‖ ^ 2)))

variable [Fintype I]

/-- Lemma 6: if the block-norm row sums are bounded by `R` and the column
sums by `C`, the operator norm is at most `√(R*C)`. This also applies to
rectangular block operators. -/
theorem block_operator_norm_le (B : I → J → E →L[𝕜] F) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hrow : ∀ i, ∑ j, ‖B i j‖ ≤ R)
    (hcol : ∀ j, ∑ i, ‖B i j‖ ≤ C) :
    ‖blockOperator B‖ ≤ Real.sqrt (R * C) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hR hC), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ i, R * ∑ j, ‖B i j‖ * ‖x j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      refine (block_row_sq_le B x i).trans (mul_le_mul_of_nonneg_right (hrow i) ?_)
      exact Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
    _ = R * ∑ j, (∑ i, ‖B i j‖) * ‖x j‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ R * ∑ j, C * ‖x j‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hR
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- Equation (37) in the proof of Lemma 7 bounds the perturbed step by
`exp(-a/2)` when the exact step has norm at most `exp(-a)` and the
local truncation error is at most `a exp(-a)/2`. -/
theorem norm_approx_step_le (T U : E →L[𝕜] F) (a : ℝ)
    (hU : ‖U‖ ≤ Real.exp (-a))
    (hError : ‖T - U‖ ≤ (a / 2) * Real.exp (-a)) :
    ‖T‖ ≤ Real.exp (-a / 2) := by
  calc
    ‖T‖ = ‖(T - U) + U‖ := by rw [sub_add_cancel]
    _ ≤ ‖T - U‖ + ‖U‖ := norm_add_le _ _
    _ ≤ (a / 2) * Real.exp (-a) + Real.exp (-a) := add_le_add hError hU
    _ = (1 + a / 2) * Real.exp (-a) := by ring
    _ ≤ Real.exp (a / 2) * Real.exp (-a) :=
      mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp (a / 2))
        (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

end Qatlib.Papers.FastFwdDissip24
