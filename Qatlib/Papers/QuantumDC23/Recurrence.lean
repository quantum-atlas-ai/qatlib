/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Reversible.RevWorkspace.Clean
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Divide-and-conquer recurrence and applications

[AllcockEtAl23], Theorems 27 and 38, reduce the BLDS cost to a recurrence
with factor `c √h` and toll scale `n^(2/3)`. We solve the inequality
on size levels `h^k`, keeping its homogeneous base term explicit.
The correctness and resource bounds of the quantum create, completion,
and noisy maximum-finding primitives from the
[locked paper](https://arxiv.org/pdf/2311.16401v1) are assumed through
the recurrence. The stock transaction example proves the exact split
used by Theorem 15.
-/

namespace Qatlib.Papers.QuantumDC23.Recurrence

/-- A recurrence with contraction ratio `a/s` and a nondecreasing overhead
has a geometric toll bound and retains its exact homogeneous term. -/
theorem solve_recurrence (time overhead : ℕ → ℝ) {a s toll : ℝ}
    (ha : 0 ≤ a) (has : a < s) (htoll : 0 ≤ toll)
    (overhead_nonneg : ∀ k, 0 ≤ overhead k) (overhead_mono : Monotone overhead)
    (step : ∀ k, time (k + 1) ≤ a * time k + toll * s ^ (k + 1) * overhead (k + 1))
    (k : ℕ) :
    time k ≤ a ^ k * time 0 + (toll * s / (s - a)) * s ^ k * overhead k := by
  have hs : 0 < s := lt_of_le_of_lt ha has
  have hdiff : 0 < s - a := sub_pos.mpr has
  let budget := toll * s / (s - a)
  have hbudget : 0 ≤ budget := div_nonneg (mul_nonneg htoll hs.le) hdiff.le
  have balance : a * budget + toll * s = budget * s := by
    dsimp [budget]
    field_simp
    ring
  change time k ≤ a ^ k * time 0 + budget * s ^ k * overhead k
  induction k with
  | zero =>
    simpa only [pow_zero, one_mul, mul_one] using
      (le_add_of_nonneg_right (mul_nonneg hbudget (overhead_nonneg 0)) :
        time 0 ≤ time 0 + budget * overhead 0)
  | succ k ih =>
    have hmono := overhead_mono (Nat.le_succ k)
    have hgrow := mul_le_mul_of_nonneg_left hmono (mul_nonneg hbudget (pow_nonneg hs.le k))
    calc
      time (k + 1) ≤ a * time k + toll * s ^ (k + 1) * overhead (k + 1) := step k
      _ ≤ a * (a ^ k * time 0 + budget * s ^ k * overhead (k + 1)) +
          toll * s ^ (k + 1) * overhead (k + 1) := by
        have htime := ih.trans (add_le_add (le_refl (a ^ k * time 0)) hgrow)
        exact add_le_add (mul_le_mul_of_nonneg_left htime ha) (le_refl _)
      _ = a ^ (k + 1) * time 0 + (a * budget + toll * s) * s ^ k * overhead (k + 1) := by
        rw [pow_succ a, pow_succ s]
        ring
      _ = a ^ (k + 1) * time 0 + budget * s ^ (k + 1) * overhead (k + 1) := by
        rw [balance, pow_succ s]
        ring

/-- The BLDS toll dominates the branching factor when `h > c^6`. -/
theorem blds_scale {h c : ℝ} (hh : 0 < h) (hc : c ^ 6 < h) :
    c * Real.sqrt h < h ^ (2 / 3 : ℝ) := by
  have sqrt_pow : Real.sqrt h ^ 6 = h ^ 3 := by
    calc
      Real.sqrt h ^ 6 = (Real.sqrt h ^ 2) ^ 3 := by ring
      _ = h ^ 3 := by rw [Real.sq_sqrt hh.le]
  have scale_pow : (h ^ (2 / 3 : ℝ)) ^ 6 = h ^ 4 := by
    have hexponent : (2 / 3 : ℝ) * (6 : ℕ) = (4 : ℕ) := by norm_num
    calc
      (h ^ (2 / 3 : ℝ)) ^ 6 = h ^ ((2 / 3 : ℝ) * (6 : ℕ)) :=
        (Real.rpow_mul_natCast hh.le _ 6).symm
      _ = h ^ 4 := by rw [hexponent, Real.rpow_natCast]
  apply lt_of_pow_lt_pow_left₀ 6 (Real.rpow_nonneg hh.le _)
  rw [mul_pow, sqrt_pow, scale_pow, show h ^ 4 = h * h ^ 3 by ring]
  exact mul_lt_mul_of_pos_right hc (pow_pos hh 3)

/-- Theorem 38's BLDS cost recurrence on powers of an integer fanout.
The overhead factor can encode the logarithmic query toll or a
polylogarithmic time toll at fixed outer memory size. -/
theorem blds_cost_bound (time overhead : ℕ → ℝ) (fanout : ℕ) (c localCost : ℝ)
    (hfanout : 2 ≤ fanout) (hc : 0 ≤ c) (hcontract : c ^ 6 < (fanout : ℝ))
    (hlocal : 0 ≤ localCost) (overhead_nonneg : ∀ k, 0 ≤ overhead k)
    (overhead_mono : Monotone overhead)
    (step : ∀ k,
      let a := c * Real.sqrt fanout
      let s := (fanout : ℝ) ^ (2 / 3 : ℝ)
      time (k + 1) ≤ a * (time k + localCost * s ^ (k + 1) * overhead (k + 1)) +
        localCost * s ^ (k + 1) * overhead (k + 1)) (k : ℕ) :
    let a := c * Real.sqrt fanout
    let s := (fanout : ℝ) ^ (2 / 3 : ℝ)
    time k ≤ a ^ k * time 0 + ((a + 1) * localCost * s / (s - a)) * s ^ k * overhead k := by
  let a := c * Real.sqrt fanout
  let s := (fanout : ℝ) ^ (2 / 3 : ℝ)
  have hpos : 0 < (fanout : ℝ) := by exact_mod_cast (show 0 < fanout by omega)
  have ha : 0 ≤ a := mul_nonneg hc (Real.sqrt_nonneg _)
  have has : a < s := blds_scale hpos hcontract
  change time k ≤ a ^ k * time 0 + ((a + 1) * localCost * s / (s - a)) * s ^ k * overhead k
  refine solve_recurrence time overhead ha has (mul_nonneg (add_nonneg ha zero_le_one) hlocal)
    overhead_nonneg overhead_mono (fun k => ?_) k
  have hstep := step k
  change time (k + 1) ≤ a * (time k + localCost * s ^ (k + 1) * overhead (k + 1)) +
    localCost * s ^ (k + 1) * overhead (k + 1) at hstep
  refine hstep.trans_eq ?_
  ring

/-- The homogeneous factor retains a factor of `c^k` on the base cost. -/
theorem blds_base_factor {h c : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    (c * Real.sqrt h) ^ k = c ^ k * Real.sqrt (h ^ k) := by
  rw [mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hh, ← Real.rpow_natCast_mul hh, mul_comm (1 / 2 : ℝ)]

/-- The toll scale at depth `k` is exactly `n^(2/3)` for size `n = h^k`. -/
theorem blds_toll_factor {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    (h ^ (2 / 3 : ℝ)) ^ k = (h ^ k) ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_mul_natCast hh, ← Real.rpow_natCast_mul hh, mul_comm (2 / 3 : ℝ)]

/-- A split-crossing trade is optimized by the minimum buy price and
maximum sell price in their respective halves, as used in Theorem 15. -/
theorem cross_trade_optimal {n : ℕ} (prices : Fin n → ℤ) (split : ℕ)
    {buy sell : Fin n} (hbuy : buy.val < split) (hsell : split ≤ sell.val)
    (min_buy : ∀ i : Fin n, i.val < split → prices buy ≤ prices i)
    (max_sell : ∀ j : Fin n, split ≤ j.val → prices j ≤ prices sell) :
    buy < sell ∧
      ∀ i j : Fin n, i.val < split → split ≤ j.val →
        prices j - prices i ≤ prices sell - prices buy := by
  refine ⟨show buy.val < sell.val from lt_of_lt_of_le hbuy hsell, ?_⟩
  intro i j hi hj
  exact sub_le_sub (max_sell j hj) (min_buy i hi)

/-- All increasing-index trades lie in one half or cross the split.
Bounds on the three cases certify the global upper bound. -/
theorem split_trade_bound {n : ℕ} (prices : Fin n → ℤ) (split : ℕ)
    (left right cross : ℤ)
    (bound_left : ∀ i j : Fin n, i < j → j.val < split → prices j - prices i ≤ left)
    (bound_right : ∀ i j : Fin n, i < j → split ≤ i.val → prices j - prices i ≤ right)
    (bound_cross : ∀ i j : Fin n, i.val < split → split ≤ j.val → prices j - prices i ≤ cross)
    {i j : Fin n} (hij : i < j) :
    prices j - prices i ≤ max (max left right) cross := by
  by_cases hleft : j.val < split
  · exact (bound_left i j hij hleft).trans
      ((le_max_left left right).trans (le_max_left _ cross))
  by_cases hright : split ≤ i.val
  · exact (bound_right i j hij hright).trans
      ((le_max_right left right).trans (le_max_left _ cross))
  exact (bound_cross i j (by omega) (by omega)).trans (le_max_right (max left right) cross)

end Qatlib.Papers.QuantumDC23.Recurrence
