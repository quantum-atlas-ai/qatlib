/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer truncation for the Carleman error envelope

[WuWangLi2024], Eq. (15) and Theorem 2.12, propose a logarithmic choice of
the truncation level. The prefactor N is controlled by a finite geometric
sum with ratio √r. This yields an explicit sufficient positive integer for
the bound in Eq. (58) whenever 0 ≤ r < 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Qatlib.Papers.CarlemanLin24.MainResults

open scoped BigOperators

/-- The last term, repeated the length of the sum, is below the finite
geometric sum and hence below the infinite geometric bound. -/
private theorem repeated_power_le_geometric (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    ((n : ℝ) + 1) * a ^ n ≤ 1 / (1 - a) := by
  calc
    ((n : ℝ) + 1) * a ^ n = ∑ _i ∈ Finset.range (n + 1), a ^ n := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range (n + 1), a ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_of_le_one ha ha1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ ≤ 1 / (1 - a) := by
      apply (le_div_iff₀ (sub_pos.mpr ha1)).mpr
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg ha _)

/-- The prefactor in the source error envelope is absorbed at the cost of
moving from the original ratio to its square root. The exponent is N−1. -/
theorem source_envelope_le (C T r : ℝ) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ((n : ℝ) + 1) * C * T * r ^ n ≤ C * T * (Real.sqrt r) ^ n / (1 - Real.sqrt r) := by
  let a := Real.sqrt r
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hr1)
  have hsq : a ^ 2 = r := Real.sq_sqrt hr0
  calc
    ((n : ℝ) + 1) * C * T * r ^ n = (((n : ℝ) + 1) * a ^ n) * (C * T * a ^ n) := by
      rw [← hsq, pow_two, mul_pow]
      ring
    _ ≤ (1 / (1 - a)) * (C * T * a ^ n) :=
      mul_le_mul_of_nonneg_right (repeated_power_le_geometric a ha0 ha1 n)
        (mul_nonneg (mul_nonneg hC hT) (pow_nonneg ha0 _))
    _ = _ := by change _ = C * T * a ^ n / (1 - a); ring

/-- A positive integer for the source tolerance. The zero-ratio case uses the
second level. At a positive ratio the ceiling rounds up the derived logarithm. -/
def sufficientTruncation (C T r δ : ℝ) : ℕ :=
  if r = 0 then 2 else
    let a := Real.sqrt r
    ⌈max 0 (Real.log (C * T / (δ * (1 - a))) / (-Real.log a))⌉₊ + 1

/-- Under the source convergence condition, the explicitly chosen truncation
level controls the entire algebraic envelope, including its N prefactor. -/
theorem sufficient_truncation_spec (C T r δ : ℝ) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hδ : 0 < δ) :
    let N := sufficientTruncation C T r δ
    1 ≤ N ∧ (N : ℝ) * C * T * r ^ (N - 1) ≤ δ := by
  dsimp only
  by_cases hz : r = 0
  · subst r
    simp [sufficientTruncation, hδ.le]
  rw [sufficientTruncation, ite_eq_right hz]
  let a := Real.sqrt r
  let q := C * T / (δ * (1 - a))
  let k : ℕ := ⌈max 0 (Real.log q / (-Real.log a))⌉₊
  change 1 ≤ k + 1 ∧ ((k + 1 : ℕ) : ℝ) * C * T * r ^ (k + 1 - 1) ≤ δ
  refine ⟨Nat.succ_le_succ (Nat.zero_le k), ?_⟩
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  by_cases hCT : C * T = 0
  · calc
      ((k : ℝ) + 1) * C * T * r ^ k = ((k : ℝ) + 1) * (C * T) * r ^ k := by ring
      _ = 0 := by rw [hCT, mul_zero, zero_mul]
      _ ≤ δ := hδ.le
  have ha0 : 0 < a := Real.sqrt_pos.2 (lt_of_le_of_ne hr0 (fun h => hz h.symm))
  have ha1 : a < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hr1)
  have hd : 0 < 1 - a := sub_pos.mpr ha1
  have hprod : 0 < C * T := lt_of_le_of_ne (mul_nonneg hC hT) (fun h => hCT h.symm)
  have hq : 0 < q := div_pos hprod (mul_pos hδ hd)
  have hh : Real.log q / (-Real.log a) ≤ (k : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hk : Real.log q ≤ (k : ℝ) * (-Real.log a) :=
    (div_le_iff₀ (neg_pos.mpr (Real.log_neg ha0 ha1))).mp hh
  have hloga : Real.log (q * a ^ k) ≤ 0 := by
    rw [Real.log_mul hq.ne' (pow_ne_zero _ ha0.ne'), Real.log_pow]
    linarith
  have hqpow : q * a ^ k ≤ 1 := by
    calc
      q * a ^ k = Real.exp (Real.log (q * a ^ k)) :=
        (Real.exp_log (mul_pos hq (pow_pos ha0 _))).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hloga
      _ = 1 := Real.exp_zero
  apply (source_envelope_le C T r hC hT hr0 hr1 k).trans
  change C * T * a ^ k / (1 - a) ≤ δ
  calc
    _ = δ * (q * a ^ k) := by
      dsimp [q]
      field_simp [hδ.ne', hd.ne']
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hqpow hδ.le
    _ = δ := mul_one _

/-- The same sufficient level has an explicit logarithmic upper bound with
the denominator in Eq. (15). The additive numerator term makes the dependence
on the fixed error constant and the convergence ratio visible. -/
theorem sufficient_truncation_log_bound (C T r δ : ℝ) (hC : 0 < C)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ : 0 < δ) (hscale : 1 ≤ T / δ) :
    (sufficientTruncation C T r δ : ℝ) ≤
      2 + 2 * (Real.log (T / δ) + |Real.log (C / (1 - Real.sqrt r))|) /
        Real.log (1 / r) := by
  let a := Real.sqrt r
  have ha0 : 0 < a := Real.sqrt_pos.2 hr0
  have ha1 : a < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hr1)
  have hd : 0 < 1 - a := sub_pos.mpr ha1
  have hlog : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha0 ha1)
  let x := T / δ
  let y := C / (1 - a)
  have hT : 0 < T := hδ.trans_le (by simpa using (le_div_iff₀ hδ).mp hscale)
  have hx : 0 < x := div_pos hT hδ
  have hy : 0 < y := div_pos hC hd
  have he : C * T / (δ * (1 - a)) = x * y := by
    dsimp [x, y]
    rw [div_mul_div_comm, mul_comm C T]
  let b := (Real.log x + |Real.log y|) / (-Real.log a)
  have hbn : 0 ≤ b := div_nonneg (add_nonneg (Real.log_nonneg hscale) (abs_nonneg _)) hlog.le
  have hu : Real.log (x * y) / (-Real.log a) ≤ b := by
    rw [Real.log_mul hx.ne' hy.ne']
    exact div_le_div_of_nonneg_right (add_le_add le_rfl (le_abs_self _)) hlog.le
  let z := max 0 (Real.log (x * y) / (-Real.log a))
  have hzb : z ≤ b := max_le hbn hu
  have hceil : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one (le_max_left _ _)
  have hden : Real.log (1 / r) = 2 * (-Real.log a) := by
    change Real.log (1 / r) = 2 * (-Real.log (Real.sqrt r))
    rw [Real.log_div one_ne_zero hr0.ne', Real.log_one, Real.log_sqrt hr0.le]
    ring
  have hlevel : (sufficientTruncation C T r δ : ℝ) ≤ 2 + b := by
    rw [sufficientTruncation, ite_eq_right hr0.ne']
    change ((⌈max 0 (Real.log (C * T / (δ * (1 - a))) / (-Real.log a))⌉₊ + 1 : ℕ) : ℝ) ≤ 2 + b
    rw [he, Nat.cast_add, Nat.cast_one]
    change (⌈z⌉₊ : ℝ) + 1 ≤ 2 + b
    linarith
  refine hlevel.trans_eq ?_
  change 2 + b = 2 + 2 * (Real.log x + |Real.log y|) / Real.log (1 / r)
  rw [hden]
  dsimp [b]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end Qatlib.Papers.CarlemanLin24.MainResults
