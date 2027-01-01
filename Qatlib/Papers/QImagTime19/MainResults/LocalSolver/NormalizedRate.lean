/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.NormalizedProduct
import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.ConjugationCommutatorExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# State error in Equation (23)

The exact normalized imaginary-time target and the normalized
product act on the same input vector. The inverse of the exact
filter bounds the effect of the final normalization, independently
of the number of Trotter cycles.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.FilterScale

namespace NormalizedProduct

open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open TimeProducts.ProductErrors

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Filter Asymptotics Topology

omit [DecidableEq ι] in
private theorem scale (x : State ι) : (‖x‖:ℂ) • normalize x = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [normalize, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)),
    one_smul]

omit [DecidableEq ι] in
private theorem scale_distance (x y : State ι) :
    ‖y‖ * ‖normalize x - normalize y‖ ≤ 2 * ‖x - y‖ := by
  have hx : ‖normalize x‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [normalize, h]
    exact (norm_normalize_eq_one h).le
  have he : ‖(‖y‖:ℂ) • normalize x - x‖ ≤ ‖x - y‖ := by
    have hs : (‖y‖:ℂ) • normalize x - x = ((‖y‖ - ‖x‖:ℝ):ℂ) • normalize x := by
      rw [Complex.ofReal_sub, sub_smul, scale]
    rw [hs, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans
      ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))
  have ht := norm_sub_le_norm_sub_add_norm_sub ((‖y‖:ℂ) • normalize x) x y
  have hu : (‖y‖:ℂ) • normalize x - y = (‖y‖:ℂ) • (normalize x - normalize y) := by
    rw [smul_sub, scale]
  rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at ht
  rw [two_mul]
  exact ht.trans (add_le_add_left he _)

private theorem target_inverse (H : Matrix ι ι ℂ) (β : ℝ) {ψ : State ι} (hψ : ‖ψ‖ = 1) :
    1 ≤ Real.exp (|β| * ‖H‖) * ‖act (filterOp H β) ψ‖ := by
  have h : ‖act (filterOp H (-β)) (act (filterOp H β) ψ)‖ ≤
      ‖filterOp H (-β)‖ * ‖act (filterOp H β) ψ‖ := Matrix.l2_opNorm_mulVec _ _
  rw [← act_mul, invert, act_one, hψ] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [filterOp, neg_neg]
  exact pf_matrix_exp_norm_le H β

/-- The operator-norm error for any imaginary-time product gives a
normalized state estimate, with a factor controlled by the exact
Hamiltonian and physical time only. -/
theorem transfer (xs : List (Matrix ι ι ℂ)) (H : Matrix ι ι ℂ) (β : ℝ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) (n : ℕ) :
    ‖normalize (act (product xs β n) ψ) - imaginaryStep H β ψ‖ ≤
      2 * Real.exp (|β| * ‖H‖) * ‖defect xs H β n‖ := by
  let x := act (product xs β n) ψ
  let y := act (filterOp H β) ψ
  have he : ‖x - y‖ ≤ ‖defect xs H β n‖ := by
    have h := Matrix.l2_opNorm_mulVec (defect xs H β n) ψ
    rw [hψ, mul_one] at h
    simpa only [x, y, act, defect, filterOp, Matrix.sub_mulVec, map_sub] using! h
  change ‖normalize x - normalize y‖ ≤ _
  calc
    _ ≤ (Real.exp (|β| * ‖H‖) * ‖y‖) * ‖normalize x - normalize y‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (target_inverse H β hψ)
    _ ≤ Real.exp (|β| * ‖H‖) * (2 * ‖defect xs H β n‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((scale_distance x y).trans
        (mul_le_mul_of_nonneg_left he (by norm_num))) (Real.exp_pos _).le
    _ = _ := by ring

/-- The constant for one ordered list, independent of the number
of repetitions and of the normalized initial state. -/
def coefficient (xs : List (Matrix ι ι ℂ)) (β : ℝ) : ℝ :=
  2 * Real.exp (|β| * ‖xs.sum‖) * errorFactor xs xs.sum β 1

/-- Finite state error for the normalized product of a list of
Hamiltonian terms. The list here is in matrix multiplication order. -/
theorem first_order (xs : List (Matrix ι ι ℂ)) (β : ℝ) {ψ : State ι} (hψ : ‖ψ‖ = 1)
    {n : ℕ} (hn : 0 < n) :
    ‖normalize (act (product xs β n) ψ) - imaginaryStep xs.sum β ψ‖ ≤
      coefficient xs β * |β/n| := by
  have h (j : ℕ) (hj : j ≤ 1) :
      suzukiSeries xs j = ((j.factorial:ℝ)⁻¹) • xs.sum^j := by
    match j with
    | 0 => simp
    | 1 => simp [pf_word_series_one]
    | _+2 => omega
  have he := global_bound xs xs.sum β 1 n le_rfl hn h
  rw [pow_one] at he
  rw [coefficient, mul_assoc (2 * Real.exp _)]
  exact (transfer xs xs.sum β hψ n).trans (mul_le_mul_of_nonneg_left he (by positivity))

/-- The same normalization argument applies to the corrected symmetric
word in Eq. (67), with the actual exponential count. -/
theorem symmetric (front : List (Matrix ι ι ℂ)) (B : Matrix ι ι ℂ) (β : ℝ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) {n : ℕ} (hn : 0 < n) :
    let xs := TimeProducts.Palindrome.symmetric front B
    let H := front.sum+B
    ((List.replicate n xs).flatten).length = n * (2*(front.length+1)-1) ∧
    ‖normalize (act (product xs β n) ψ) - imaginaryStep H β ψ‖ ≤
      2 * Real.exp (|β| * ‖H‖) * errorFactor xs H β 2 * |β/n|^2 := by
  intro xs H
  have he := corrected_finite front B β n hn
  exact ⟨he.1, (transfer xs H β hψ n).trans
    ((mul_le_mul_of_nonneg_left he.2 (by positivity)).trans_eq (by ring))⟩

variable [NeZero m]

/-- Equation (23) in the order printed in the article. The physical
recursion is supplied with the rightmost term first. -/
theorem equation_twenty_three (H : Fin m → Matrix ι ι ℂ) (β : ℝ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) {n : ℕ} (hn : 0 < n) :
    ‖trotterSeq (fun i => H i.rev) (β/n) ψ (n*m) - imaginaryStep (∑ i, H i) β ψ‖ ≤
      coefficient (List.ofFn H) β * |β/n| := by
  rw [printed H β hψ]
  simpa only [List.sum_ofFn] using first_order (List.ofFn H) β hψ hn

/-- The same finite estimate for the chronological indexing used by
the feedback and trajectory interfaces. -/
theorem chronological_error (H : Fin m → Matrix ι ι ℂ) (β : ℝ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) {n : ℕ} (hn : 0 < n) :
    ‖trotterSeq H (β/n) ψ (n*m) - imaginaryStep (∑ i, H i) β ψ‖ ≤
      coefficient (factors H) β * |β/n| := by
  rw [chronological H β hψ]
  simpa only [factors_sum] using first_order (factors H) β hψ hn

/-- Fixed-time convergence rate for the normalized trajectory. -/
theorem rate (H : Fin m → Matrix ι ι ℂ) (β : ℝ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) :
    (fun n : ℕ => trotterSeq H (β/n) ψ (n*m) - imaginaryStep (∑ i, H i) β ψ)
      =O[atTop] (fun n : ℕ => β/n) := by
  apply IsBigO.of_bound (coefficient (factors H) β)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_eq_abs]
  exact chronological_error H β hψ hn

/-- For fixed terms, time and input the normalized products converge
to the exact normalized continuous imaginary-time state. -/
theorem convergence (H : Fin m → Matrix ι ι ℂ) (β : ℝ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) :
    Tendsto (fun n : ℕ => trotterSeq H (β/n) ψ (n*m)) atTop (𝓝 (imaginaryStep (∑ i, H i) β ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact ((rate H β hψ).trans_tendsto
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).norm.trans
      (by simp)

end NormalizedProduct

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
