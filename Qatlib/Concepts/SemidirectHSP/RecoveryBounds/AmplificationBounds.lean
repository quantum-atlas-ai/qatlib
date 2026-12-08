/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Scalar error accumulation and repetition

Bounds accumulated errors by a telescoping sum and relates independent repetition
to logarithmic failure bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

noncomputable section

namespace Qatlib.Concepts.SemidirectHSP.AmplificationBounds

/-- Sum the consecutive error bounds to control the endpoint difference. -/
theorem hybrid_telescope (P : ℕ → ℝ) (ε : ℕ → ℝ) (G : ℕ)
    (h : ∀ k, k < G → |P (k + 1) - P k| ≤ ε k) :
    |P G - P 0| ≤ ∑ k ∈ range G, ε k := by
  have htel : P G - P 0 = ∑ k ∈ range G, (P (k + 1) - P k) := by
    rw [Finset.sum_range_sub (fun k => P k) G]
  rw [htel]
  calc |∑ k ∈ range G, (P (k + 1) - P k)| ≤ ∑ k ∈ range G, |P (k + 1) - P k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range G, ε k := by
        exact Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))

/-- A uniform bound on each consecutive error gives a linear endpoint bound. -/
theorem hybrid_telescope_const (P : ℕ → ℝ) (G : ℕ) (ε : ℝ)
    (h : ∀ k, k < G → |P (k + 1) - P k| ≤ ε) :
    |P G - P 0| ≤ G * ε := by
  calc |P G - P 0| ≤ ∑ _k ∈ range G, ε := hybrid_telescope P (fun _ => ε) G h
    _ = G * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- An absolute endpoint bound gives a one-sided success lower bound. -/
theorem succ_lower_of_telescope (P : ℕ → ℝ) (G : ℕ) (δ : ℝ)
    (h : |P G - P 0| ≤ δ) : P 0 - δ ≤ P G := by
  have := (abs_le.mp h).1
  linarith

/-- Lower-bound a product of success factors by one minus the sum of their failure factors. -/
theorem prod_one_sub_ge_one_sub_sum (G : ℕ) (ε : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ ε i) (h1 : ∀ i, ε i ≤ 1) :
    1 - ∑ i ∈ range G, ε i ≤ ∏ i ∈ range G, (1 - ε i) := by
  induction G with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum : 0 ≤ ∑ i ∈ range n, ε i :=
      Finset.sum_nonneg (fun i _ => h0 i)
    have hlast : 0 ≤ ε n := h0 n
    have hR : 0 ≤ ∏ i ∈ range n, (1 - ε i) :=
      Finset.prod_nonneg (fun i _ => by linarith [h1 i])
    by_cases hcase : 1 ≤ ∑ i ∈ range n, ε i
    · have h1n : 0 ≤ 1 - ε n := by linarith [h1 n]
      have hpos : 0 ≤ (∏ i ∈ range n, (1 - ε i)) * (1 - ε n) := mul_nonneg hR h1n
      linarith
    · have h1n : 0 ≤ 1 - ε n := by linarith [h1 n]
      have step1 : (1 - ∑ i ∈ range n, ε i) * (1 - ε n)
          ≤ (∏ i ∈ range n, (1 - ε i)) * (1 - ε n) :=
        mul_le_mul_of_nonneg_right ih h1n
      have step2 : 1 - (∑ i ∈ range n, ε i + ε n)
          ≤ (1 - ∑ i ∈ range n, ε i) * (1 - ε n) := by
        nlinarith [mul_nonneg hsum hlast]
      linarith

/-- Bernoulli's inequality gives a linear lower bound on repeated success factors. -/
theorem bernoulli_pow (G : ℕ) (ε : ℝ) (_h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 - G * ε ≤ (1 - ε)^G := by
  induction G with
  | zero => simp
  | succ n ih =>
    have hn : (0:ℝ) ≤ 1 - ε := by linarith
    have key : (1 - n * ε) * (1 - ε) ≤ (1 - ε)^n * (1 - ε) :=
      mul_le_mul_of_nonneg_right ih hn
    have hexp : (1 - n * ε) * (1 - ε) = 1 - ((n:ℝ) + 1) * ε + n * ε^2 := by ring
    have hsq : 0 ≤ (n:ℝ) * ε^2 := by positivity
    have hpow : (1 - ε)^(n + 1) = (1 - ε)^n * (1 - ε) := by ring
    push_cast
    nlinarith [key, hexp, hsq, hpow]

/-- The product of three success factors is at least one minus the sum of three failure factors. -/
theorem prod_three_one_sub_ge (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (_ha1 : a ≤ 1) (_hb1 : b ≤ 1) (hc1 : c ≤ 1) :
    1 - (a + b + c) ≤ (1 - a) * (1 - b) * (1 - c) := by
  have h1 : 0 ≤ 1 - c := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) h1, mul_nonneg ha hc, mul_nonneg hb hc,
    mul_nonneg (mul_nonneg ha hb) hc]

/-- For a unit-interval weight, proportional loss is bounded by the full loss. -/
theorem mul_one_sub_ge_sub (q D : ℝ) (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hD : 0 ≤ D) :
    q - D ≤ q * (1 - D) := by
  nlinarith [mul_nonneg _hq0 hD]

/-- Rewrite the threshold for a repeated success factor in logarithmic form. -/
theorem pow_ge_half_iff (G : ℕ) (ε : ℝ) (_h0 : 0 ≤ ε) (h1 : ε < 1) :
    (1 - ε)^G ≥ 1/2 ↔ (G:ℝ) * (-Real.log (1 - ε)) ≤ Real.log 2 := by
  have hpos : 0 < 1 - ε := by linarith
  nth_rewrite 1 [← Real.exp_log hpos]
  rw [← Real.exp_nat_mul]
  have hhalf : Real.exp (Real.log (2⁻¹)) = 1/2 := by
    rw [Real.exp_log (by norm_num)]
    norm_num
  rw [← hhalf, ge_iff_le, Real.exp_le_exp]
  have hlog : Real.log (2⁻¹) = -Real.log 2 := Real.log_inv 2
  rw [hlog]
  constructor <;> intro h <;> nlinarith

/-- The negative logarithm of the success factor dominates the failure probability. -/
theorem neg_log_one_sub_ge (ε : ℝ) (_h0 : 0 ≤ ε) (h1 : ε < 1) :
    ε ≤ -Real.log (1 - ε) := by
  have hpos : 0 < 1 - ε := by linarith
  have hexp : 1 - ε ≤ Real.exp (-ε) := by
    have := Real.add_one_le_exp (-ε)
    linarith
  have := (Real.log_le_iff_le_exp hpos).mpr hexp
  linarith

/-- The stated preparation, measurement and success thresholds give at least one-half overall success. -/
theorem threshold_constant (ep em s : ℝ) (_hep0 : 0 ≤ ep) (_hem0 : 0 ≤ em)
    (hep : ep ≤ 1/10) (hem : em ≤ 1/10) (_hs0 : 0 ≤ s) (hs : 343/500 ≤ s) :
    1/2 ≤ (1 - ep) * (1 - em)^2 * s := by
  have h1 : (9:ℝ)/10 ≤ 1 - ep := by linarith
  have h1n : (0:ℝ) ≤ 1 - em := by linarith
  have h2' : (9:ℝ)/10 ≤ 1 - em := by linarith
  have hmm : (0:ℝ) ≤ 9/10 := by norm_num
  have h3 : (81:ℝ)/100 ≤ (1 - em)^2 := by
    have := mul_le_mul h2' h2' hmm h1n
    nlinarith [this]
  have h4 : (0:ℝ) ≤ 81/100 := by norm_num
  have h5 : ((9:ℝ)/10) * (81/100) ≤ (1-ep) * (1-em)^2 :=
    mul_le_mul h1 h3 h4 (by linarith)
  have h6 : (0:ℝ) ≤ (1-ep) * (1-em)^2 := by positivity
  have h7 : ((9:ℝ)/10) * (81/100) * (343/500) ≤ (1-ep) * (1-em)^2 * s :=
    mul_le_mul h5 hs (by norm_num) h6
  norm_num at h7 ⊢
  linarith

/-- An attenuation product of at least one-half retains at least half the starting bound. -/
theorem poly_preserved (q0 P prod : ℝ) (hq0 : 0 ≤ q0)
    (hP : q0 * prod ≤ P) (hprod : 1/2 ≤ prod) : q0 / 2 ≤ P := by
  have h : q0 * (1/2) ≤ q0 * prod := mul_le_mul_of_nonneg_left hprod hq0
  linarith

/-- Halving the success scale costs at most twice as many repetitions in this scalar bound. -/
theorem reps_double (L q0 P : ℝ) (hL : 0 ≤ L) (hq0 : 0 < q0) (hP : q0/2 ≤ P) :
    L / P ≤ 2 * (L / q0) := by
  have hPpos : 0 < P := by linarith
  have h1 : L / P ≤ L / (q0 / 2) := by
    exact div_le_div_of_nonneg_left hL (by linarith) hP
  have h2 : L / (q0 / 2) = 2 * (L / q0) := by
    field_simp
  linarith

end Qatlib.Concepts.SemidirectHSP.AmplificationBounds
