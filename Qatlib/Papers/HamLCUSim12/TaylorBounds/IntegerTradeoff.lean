/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Qatlib.Papers.HamLCUSim12.TaylorBounds.LogTradeoff
public import Qatlib.Papers.HamLCUSim12.Multiproduct.EtaMaximum

@[expose] public section

/-!
# Integer orders and the auxiliary error budget

For fixed `B > 1`, the logarithm of the dominant factor in [ChildsWiebe2012],
Eq. (80), has the form `A x + log B / (4 x)`. The ceiling in Eq. (81) need
not minimize this expression over positive integers. Its logarithmic cost is
nevertheless within A of the continuous minimum. At the coefficient A of
Eq. (80) the ceiling also keeps the order-dependent constraint on the error
budget inactive. These are scalar estimates. They concern neither the accuracy
of a retry protocol nor the cost of its physical implementation.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, pp. 13–14.
-/

open Qatlib.Papers.HamLCUSim12.Multiproduct

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.TaylorBounds

/-- Logarithm of the dominant exponential factor in Eq. (80). -/
def orderExponent (A B x : ℝ) : ℝ := A * x + Real.log B / (4 * x)

/-- The integer prescription in Eq. (81) for a fixed ratio B. -/
def ceilingOrder (A B : ℝ) : ℕ := ⌈Real.sqrt (Real.log B / (4 * A))⌉₊

/-- At a positive integer k the comparison with every other positive integer
reduces to the two adjacent comparisons. For k = 1 the lower inequality follows
from `1 < B`. -/
theorem orderExponent_min_iff {A B : ℝ} (hA : 0 < A) (hB : 1 < B)
    {k : ℕ} (hk : 0 < k) :
    (∀ n : ℕ, 0 < n → orderExponent A B k ≤ orderExponent A B n) ↔
      4 * A * (k : ℝ) * (k - 1 : ℝ) ≤ Real.log B ∧
        Real.log B ≤ 4 * A * (k : ℝ) * (k + 1 : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have cmp (n : ℕ) (hn : 0 < n) :
      orderExponent A B k ≤ orderExponent A B n ↔
        0 ≤ ((n : ℝ) - k) * (4 * A * k * n - Real.log B) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    unfold orderExponent
    field_simp
    constructor <;> intro hj <;> linarith
  constructor
  · intro h
    constructor
    · by_cases he : k = 1
      · subst k
        simpa using (Real.log_pos hB).le
      have hu : 0 < k - 1 := by omega
      have hx := (cmp _ hu).mp (h _ hu)
      rw [Nat.cast_sub hk, Nat.cast_one] at hx
      linarith
    · have hx := (cmp _ (Nat.succ_pos k)).mp (h _ (Nat.succ_pos k))
      rw [Nat.cast_succ] at hx
      linarith
  · rintro ⟨hl, hu⟩ n hn
    apply (cmp n hn).mpr
    rcases lt_trichotomy n k with h | h | h
    · have hx : (n : ℝ) + 1 ≤ k := by exact_mod_cast (show n + 1 ≤ k by omega)
      refine mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr ?_)
      exact (mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) ≤ k - 1) (by positivity)).trans hl
    · simp [h]
    · have hx : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
      exact mul_nonneg (by linarith)
        (sub_nonneg.mpr (hu.trans (mul_le_mul_of_nonneg_left hx (by positivity))))

/-- For every positive integer n there is a ratio B for which the continuous
minimizer lies strictly between n and n+1, the ceiling selects n+1 and the
smaller integer n costs strictly less. Thus even at unbounded orders the ceiling
need not be the integer minimizer. -/
theorem ceilingOrder_counterexample {A : ℝ} (hA : 0 < A) (n : ℕ) (hn : 0 < n) :
    let B := Real.exp (4 * A * ((n : ℝ) ^ 2 + n / 2))
    1 < B ∧ ceilingOrder A B = n + 1 ∧
      orderExponent A B n < orderExponent A B ((n + 1 : ℕ) : ℝ) := by
  intro B
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : Real.log B = 4 * A * ((n : ℝ) ^ 2 + n / 2) := Real.log_exp _
  refine ⟨Real.one_lt_exp_iff.mpr (by positivity), ?_, ?_⟩
  · rw [ceilingOrder, he, mul_div_cancel_left₀ _ (by positivity)]
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero n)).mpr
    rw [Nat.succ_sub_one, Nat.cast_succ]
    exact ⟨(Real.lt_sqrt hp.le).mpr (by linarith), Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith⟩⟩
  · rw [orderExponent, orderExponent, he, Nat.cast_succ]
    field_simp
    nlinarith [mul_pos hA hp]

/-- The rounded exponent lies between the continuous minimum and that minimum
plus A, uniformly in the ratio B. -/
theorem rounded_order_bounds {A B : ℝ} (hA : 0 < A) (hB : 1 < B) :
    let k := ceilingOrder A B
    0 < k ∧ Real.sqrt (A * Real.log B) ≤ orderExponent A B k ∧
      orderExponent A B k ≤ Real.sqrt (A * Real.log B) + A := by
  let x := Real.sqrt (Real.log B / (4 * A))
  have hx : 0 < x := Real.sqrt_pos.mpr (div_pos (Real.log_pos hB) (by positivity))
  have hsq : Real.log B = 4 * A * x ^ 2 := by
    rw [show x ^ 2 = Real.log B / (4 * A) from Real.sq_sqrt
      (div_nonneg (Real.log_pos hB).le (by positivity))]
    field_simp
  have he : orderExponent A B x = Real.sqrt (A * Real.log B) := by
    rw [orderExponent, hsq,
      show 4 * A * x ^ 2 / (4 * x) = A * x by field_simp,
      show A * (4 * A * x ^ 2) = (2 * A * x) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  intro k
  have hl : x ≤ k := Nat.le_ceil x
  have hu : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hk := hx.trans_le hl
  refine ⟨by exact_mod_cast hk, log_min_le hA hB hk, ?_⟩
  rw [← he, orderExponent, orderExponent]
  have hq := div_le_div_of_nonneg_left (Real.log_pos hB).le
    (show 0 < 4 * x by positivity) (show 4 * x ≤ 4 * k by linarith)
  nlinarith [mul_lt_mul_of_pos_left hu hA]

/-- Rounding does not activate the budget constraint `B ≥ k^(4k)` when
`A ≥ 2`. The bound holds for all B above one, including the range where k = 1. -/
theorem ceilingOrder_power_le {A B : ℝ} (hA : 2 ≤ A) (hB : 1 < B) :
    let k := ceilingOrder A B
    (k : ℝ) ^ (4 * k) ≤ B := by
  let x := Real.sqrt (Real.log B / (4 * A))
  have hp : 0 < A := by linarith
  have hx : 0 < x := Real.sqrt_pos.mpr (div_pos (Real.log_pos hB) (by positivity))
  have hsq : Real.log B = 4 * A * x ^ 2 := by
    rw [show x ^ 2 = Real.log B / (4 * A) from Real.sq_sqrt
      (div_nonneg (Real.log_pos hB).le (by positivity))]
    field_simp
  intro k
  have hu : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hk : 0 < k := (rounded_order_bounds hp hB).1
  by_cases hone : k = 1
  · simpa [hone] using hB.le
  have htwo : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hsize : (k : ℝ) ≤ 2 * x := by linarith
  have hlog : Real.log k ≤ x := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  apply (Real.log_le_log_iff (by positivity) (by linarith : 0 < B)).mp
  rw [Real.log_pow, hsq]
  push_cast
  calc
    _ ≤ 4 * (k : ℝ) * x := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 4 * (2 * x) * x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsize (by norm_num)) hx.le
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg x)]

/-- The coefficient in the dominant exponent of Eq. (80), evaluated at the
true maximum of Eq. (21). -/
def tradeoffSlope : ℝ := 1 + Real.log etaMaximum / 2 + Real.log (25 / 3)

/-- Tight enough bounds on the coefficient to control both rounding and the
square-root constant 1.6 from Eq. (82). -/
theorem tradeoffSlope_bounds : 2 ≤ tradeoffSlope ∧ Real.sqrt tradeoffSlope ≤ 8 / 5 := by
  obtain ⟨hl, hh, _⟩ := etaMaximum_bounds
  have hp : 0 < etaMaximum := by linarith
  have hlog : 2 ≤ Real.log (etaMaximum * (25 / 3 : ℝ) ^ 2) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [Real.log_mul hp.ne' (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  exact ⟨by unfold tradeoffSlope; linarith, (log_optimal etaMaximum 2 hl hh (by norm_num)).1⟩

/-- The integer prescription leaves the auxiliary tolerance equal to the
external tolerance and controls the exponential factor up to a fixed multiplier.
Here the external tolerance `δ = min(1, ε, β)` is used to select the order before
evaluating the order-dependent `errorBudget`. This is a bound for the scalar
objective in Eqs. (80)–(82). -/
theorem rounded_tradeoff (m h t ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β)
    (hscale : min 1 (min ε β) < m * h * t) :
    let δ := min 1 (min ε β)
    let B := m * h * t / δ
    let k := ceilingOrder tradeoffSlope B
    0 < k ∧ errorBudget m h t ε β k = δ ∧
      Real.exp (orderExponent tradeoffSlope B k) ≤
        Real.exp tradeoffSlope * Real.exp ((8 / 5) * Real.sqrt (Real.log B)) := by
  intro δ B k
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hb : 1 < B := (one_lt_div hd).mpr hscale
  obtain ⟨hl, hu⟩ := tradeoffSlope_bounds
  have hp : 0 < tradeoffSlope := by linarith
  obtain ⟨hk, _, hcost⟩ := rounded_order_bounds hp hb
  have hpow : (k : ℝ) ^ (4 * k) ≤ B := ceilingOrder_power_le hl hb
  have hk' : 0 < k := hk
  refine ⟨hk, ?_, ?_⟩
  · have hx : δ ≤ m * h * t / (k : ℝ) ^ (4 * k) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_comm]
      exact (le_div_iff₀ hd).mp hpow
    rw [errorBudget, Real.rpow_natCast, ← min_assoc ε β, ← min_assoc, min_eq_left hx]
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Real.sqrt_mul hp.le] at hcost
    have hq := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg (Real.log B))
    exact hcost.trans (by linarith only [hq])

end Qatlib.Papers.HamLCUSim12.TaylorBounds
