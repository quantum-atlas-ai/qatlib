/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.LCUDeferred.SubtractionRetryTailStat

@[expose] public section

/-!
# Exponential tail bound for subtraction retries

This module proves `SubtractionRetryTail` using the Bernoulli product amplitudes of
`retryState`. A generating-function identity bounds the probability of at least `2 * r + 1` true
outcomes among `3 * r` independent trials when each parameter is between zero and one half.

Equation (65) in [ChildsWiebe2012] compares the Chernoff exponent with 1/13 in the
wrong direction. The generating function at two gives a stronger bound, sufficient
to recover the stated exhaustion probability for this product law. The simulation
error conditioned on successful retries requires a separate argument.

## Main statements

* `retry_weighted_sum`: evaluates the moment weighted by powers of two.
* `retry_rational_tail`: bounds exhaustion mass by `(1 / 2) * (27 / 32) ^ r`.
* `retry_tail_thirteen` gives the intended `exp (-r / 13)` estimate.
* `subtractionRetryTail` also provides the earlier `exp (-r / 14)` contract.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012]
-/

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.HamLCUSim12.LCUDeferred

open scoped BigOperators

/-- When all parameters lie in `[0, 1 / 2]`, the Born mass of a retry string is the product of
`p i` at true bits and `1 - p i` at false bits. -/
private theorem retry_born (m : ℕ) (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hhalf : ∀ i, p i ≤ 1 / 2) (z : Fin m → Bool) :
    BornProb (retryState m p) z = ∏ i, if z i then p i else 1 - p i := by
  simp only [BornProb, retryState, norm_prod]
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _hi
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt]
  cases z i <;> simp <;> linarith [hp i, hhalf i]

/-- For retry parameters in `[0, 1 / 2]`, summing Born masses weighted by two to the number of
true outcomes gives `∏ i, (1 + p i)`. -/
private theorem retry_weighted_sum (m : ℕ) (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hhalf : ∀ i, p i ≤ 1 / 2) :
    (∑ z : Fin m → Bool,
      (2 : ℝ) ^ (Finset.univ.filter fun i : Fin m => z i).card *
        BornProb (retryState m p) z) = ∏ i, (1 + p i) := by
  have hweight (z : Fin m → Bool) :
      (2 : ℝ) ^ (Finset.univ.filter fun i : Fin m => z i).card *
        BornProb (retryState m p) z =
          ∏ i, if z i then 2 * p i else 1 - p i := by
    have hc : (∏ i : Fin m, if z i then (2 : ℝ) else 1) =
        2 ^ (Finset.univ.filter fun i : Fin m => z i).card := by
      rw [← Finset.prod_filter]
      simp
    rw [retry_born m p hp hhalf z, ← hc, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _hi
    cases z i <;> simp
  simp_rw [hweight]
  rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => if b then 2 * p i else 1 - p i)]
  apply Finset.prod_congr rfl
  intro i _hi
  simp
  ring

/-- With each retry parameter in `[0, 1 / 2]`, exhaustion after `3 * r` trials has mass at most
`(1 / 2) * (27 / 32) ^ r`. -/
theorem retry_rational_tail (r : ℕ) (p : Fin (3 * r) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hhalf : ∀ i, p i ≤ 1 / 2) :
    MeasureProb (retryState (3 * r) p) (retryExhausted r) ≤
      (1 / 2 : ℝ) * (27 / 32 : ℝ)^r := by
  let S := retryExhausted r
  have hborn (z : Fin (3 * r) → Bool) : 0 ≤ BornProb (retryState (3 * r) p) z := by
    unfold BornProb
    positivity
  have hm : (2 : ℝ)^(2 * r + 1) * MeasureProb (retryState (3 * r) p) S ≤
      ∏ i : Fin (3 * r), (1 + p i) := by
    calc
      _ = ∑ z ∈ S, (2 : ℝ)^(2 * r + 1) * BornProb (retryState (3 * r) p) z := by
        simp [MeasureProb, Finset.mul_sum]
      _ ≤ ∑ z ∈ S,
          (2 : ℝ)^(Finset.univ.filter fun i : Fin (3 * r) => z i).card *
            BornProb (retryState (3 * r) p) z := by
        apply Finset.sum_le_sum
        intro z hz
        apply mul_le_mul_of_nonneg_right _ (hborn z)
        apply pow_le_pow_right₀ (by norm_num)
        exact (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z : Fin (3 * r) → Bool,
          (2 : ℝ)^(Finset.univ.filter fun i : Fin (3 * r) => z i).card *
            BornProb (retryState (3 * r) p) z := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro z _hz _hnz
        exact mul_nonneg (by positivity) (hborn z)
      _ = _ := retry_weighted_sum (3 * r) p hp hhalf
  have hprod : (∏ i : Fin (3 * r), (1 + p i)) ≤ (3 / 2 : ℝ)^(3 * r) := by
    calc
      _ ≤ ∏ _i : Fin (3 * r), (3 / 2 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i _hi
          linarith [hp i]
        · intro i _hi
          linarith [hhalf i]
      _ = _ := by simp [div_pow]
  have hscale : (2 : ℝ)^(2 * r + 1) * ((1 / 2 : ℝ) * (27 / 32 : ℝ)^r) =
      (3 / 2 : ℝ)^(3 * r) := by
    simp only [pow_add, pow_mul, pow_one]
    calc
      _ = ((2 : ℝ)^2 * (27 / 32))^r := by rw [mul_pow]; ring
      _ = ((3 / 2 : ℝ)^3)^r := by congr 1; norm_num
  have hcompare : (2 : ℝ)^(2 * r + 1) * MeasureProb (retryState (3 * r) p) S ≤
      (2 : ℝ)^(2 * r + 1) * ((1 / 2 : ℝ) * (27 / 32 : ℝ)^r) := by
    rw [hscale]
    exact hm.trans hprod
  exact le_of_mul_le_mul_left hcompare (by positivity)

/-- The exponent coefficient from the Chernoff substitution in Eq. (65)
of arXiv:1202.5822v1 is strictly smaller than the claimed 1/13. -/
theorem retry_printed_exponent_lt : 2 * Real.log (4 / 3) - 1 / 2 < 1 / 13 := by
  have he : Real.log (4 / 3) < 15 / 52 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4 / 3)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 52) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- The base-two exponential moment bound implies the intended exponential rate. -/
theorem retry_ratio_lt_exp (r : ℕ) :
    (1 / 2 : ℝ) * (27 / 32 : ℝ) ^ r < Real.exp (-(r : ℝ) / 13) := by
  have he : Real.exp (1 / 13) ≤ (13 / 12 : ℝ) := by
    convert Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1 / 13) (by norm_num : (1 / 13 : ℝ) < 1) using 1
    norm_num
  have hb : (27 / 32 : ℝ) ≤ Real.exp (-(1 : ℝ) / 13) := by
    rw [show -(1 : ℝ) / 13 = -(1 / 13) by ring, Real.exp_neg, ← one_div]
    apply (le_div_iff₀ (Real.exp_pos (1 / 13))).2
    calc
      (27 / 32 : ℝ) * Real.exp (1 / 13) ≤ (27 / 32) * (13 / 12) := by gcongr
      _ ≤ 1 := by norm_num
  calc
    _ < (27 / 32 : ℝ) ^ r := mul_lt_of_lt_one_left (by positivity) (by norm_num)
    _ ≤ (Real.exp (-(1 : ℝ) / 13)) ^ r := pow_le_pow_left₀ (by norm_num) hb r
    _ = Real.exp (-(r : ℝ) / 13) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Under the independent product law, each of the 3r trials may have its own
failure probability in [0, 1/2]. More than 2r failures have probability below
`exp (-r / 13)`, as required for the retry count in Lemma 11. -/
theorem retry_tail_thirteen (r : ℕ) (p : Fin (3 * r) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hhalf : ∀ i, p i ≤ 1 / 2) :
    MeasureProb (retryState (3 * r) p) (retryExhausted r) < Real.exp (-(r : ℝ) / 13) :=
  (retry_rational_tail r p hp hhalf).trans_lt (retry_ratio_lt_exp r)

/-- The earlier retry bound with denominator 14 follows by monotonicity. -/
theorem subtractionRetryTail : SubtractionRetryTail := by
  intro r _hr p hp hhalf
  exact (retry_tail_thirteen r p hp hhalf).le.trans
    (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r]))

end Qatlib.Papers.HamLCUSim12.LCUDeferred
