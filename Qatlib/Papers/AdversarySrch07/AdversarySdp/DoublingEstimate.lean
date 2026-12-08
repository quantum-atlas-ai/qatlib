/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.DualBounds
public import Mathlib.Analysis.Asymptotics.Defs
import Qatlib.Papers.AdversarySrch07.MainResults.Asymptotic
import Mathlib.Analysis.Real.Pi.Wallis

@[expose] public section

/-!
# The change in the nonnegative ordered-search value under doubling

[ChildsLee2008], Theorem 1 and p. 12, use the change between the nonnegative
semidefinite program values at sizes `n` and `2 * n` to bound the signed program.
The optimal value has a single middle square at odd sizes. Wallis's inequalities
give a direct estimate for the difference of these two values.
-/

set_option autoImplicit false

open scoped Asymptotics BigOperators Classical
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.Asymptotic
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- The closed form for the nonnegative optimum, with the extra middle square at odd size. -/
noncomputable def explicitPositiveValue (n : ℕ) : ℝ :=
  2 * (∑ i ∈ Finset.range (n / 2), xi i ^ 2) + if Odd n then xi (n / 2) ^ 2 else 0

/-- The explicit value at size twice `m` is twice the sum of the first `m` squares. -/
theorem explicit_positive_value_even (m : ℕ) :
    explicitPositiveValue (2 * m) = 2 * (∑ i ∈ Finset.range m, xi i ^ 2) := by
  have h : ¬ Odd (2 * m) := by rintro ⟨k, hk⟩; omega
  simp [explicitPositiveValue, h, show 2 * m / 2 = m by omega]

/-- At odd size, the optimum adds the square of the middle coefficient. -/
theorem explicit_positive_value_odd (m : ℕ) :
    explicitPositiveValue (2 * m + 1) =
      2 * (∑ i ∈ Finset.range m, xi i ^ 2) + xi m ^ 2 := by
  have h : Odd (2 * m + 1) := ⟨m, rfl⟩
  simp [explicitPositiveValue, h, show (2 * m + 1) / 2 = m by omega]

/-- The nonnegative primal and dual of [ChildsLee2008], Theorem 1, attain the explicit value
at every positive size. -/
theorem optimal_value_explicit (n : ℕ) (hn : 0 < n) :
    IsGreatest (primalValues n) (explicitPositiveValue n) ∧
      IsLeast (dualValues n) (explicitPositiveValue n) := by
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    have hm : 0 < n / 2 := by omega
    simpa only [← explicit_positive_value_even, ← he] using optimal_value_even (n / 2) hm
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [← explicit_positive_value_odd, ← ho] using optimal_value_odd (n / 2)

/-- Twice the length-`n` sum of squares is at most two above the closed-form value at size
`n`. This includes every positive size, using the same estimate for the odd and even tails. -/
theorem twice_xi_sum_le_explicit_positive_value_add_two (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, xi i ^ 2) ≤ explicitPositiveValue n + 2 := by
  let m := n / 2
  have hsplit : (∑ i ∈ Finset.range n, xi i ^ 2) =
      (∑ i ∈ Finset.range m, xi i ^ 2) + ∑ i ∈ Finset.range (n - m), xi (m + i) ^ 2 := by
    conv_lhs => rw [show n = m + (n - m) by dsimp [m]; omega]
    exact Finset.sum_range_add (fun i => xi i ^ 2) m (n - m)
  have hcount : n - m ≤ m + 1 := by dsimp [m]; omega
  have htail : (∑ i ∈ Finset.range (n - m), xi (m + i) ^ 2) ≤ 1 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (n - m), (1 : ℝ) / ((m : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro i _
        refine (xi_sq_le_inv_succ (m + i)).trans ?_
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) i]
      _ = ((n - m : ℕ) : ℝ) / ((m : ℝ) + 1) := by
        simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hcount)
  have hmiddle : 0 ≤ (if Odd n then xi m ^ 2 else 0) := by
    split_ifs <;> positivity
  unfold explicitPositiveValue
  change 2 * (∑ i ∈ Finset.range n, xi i ^ 2) ≤
    2 * (∑ i ∈ Finset.range m, xi i ^ 2) + (if Odd n then xi m ^ 2 else 0) + 2
  rw [hsplit]
  linarith

/-- Under doubling, the nonnegative optimum increases by at most two at any positive size. -/
theorem explicit_positive_value_double_le (n : ℕ) :
    explicitPositiveValue (2 * n) ≤ explicitPositiveValue n + 2 := by
  rw [explicit_positive_value_even]
  exact twice_xi_sum_le_explicit_positive_value_add_two n

/-- The squared central-binomial coefficient is a reciprocal of the finite Wallis product. -/
private theorem wallis_mul_xi_sq (i : ℕ) :
    Real.Wallis.W i * ((2 * (i : ℝ) + 1) * xi i ^ 2) = 1 := by
  induction i with
  | zero => norm_num [Real.Wallis.W, xi_zero]
  | succ i ih =>
    rw [Real.Wallis.W_succ, xi_succ_ratio]
    push_cast
    calc
      _ = Real.Wallis.W i * ((2 * (i : ℝ) + 1) * xi i ^ 2) := by
        field_simp (disch := positivity)
        ring
      _ = 1 := ih

/-- Wallis bounds the squared coefficient between two consecutive scaled reciprocals. -/
theorem pi_mul_xi_sq_bounds (i : ℕ) (hi : 0 < i) :
    ((i : ℝ) + 1)⁻¹ ≤ Real.pi * xi i ^ 2 ∧
      Real.pi * xi i ^ 2 ≤ (i : ℝ)⁻¹ := by
  let x : ℝ := i
  have hx : 0 < x := by simpa only [x] using (Nat.cast_pos.mpr hi : 0 < (i : ℝ))
  let a := Real.pi * xi i ^ 2
  have ha : 0 ≤ a := mul_nonneg Real.pi_pos.le (sq_nonneg _)
  have hnonneg : 0 ≤ (2 * x + 1) * xi i ^ 2 := by positivity
  have hlo := mul_le_mul_of_nonneg_right (Real.Wallis.W_le i) hnonneg
  have hhi := mul_le_mul_of_nonneg_right (Real.Wallis.le_W i) hnonneg
  have hidentity : Real.Wallis.W i * ((2 * x + 1) * xi i ^ 2) = 1 :=
    wallis_mul_xi_sq i
  rw [hidentity] at hlo hhi
  change (x + 1)⁻¹ ≤ a ∧ a ≤ x⁻¹
  constructor
  · have hscale : 1 ≤ a * (x + 1 / 2) := by
      calc
        _ ≤ Real.pi / 2 * ((2 * x + 1) * xi i ^ 2) := hlo
        _ = _ := by dsimp [a]; ring
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith only [hscale, ha]
  · change (2 * x + 1) / (2 * x + 2) * (Real.pi / 2) * ((2 * x + 1) * xi i ^ 2) ≤ 1 at hhi
    have hrew : (2 * x + 1) / (2 * x + 2) * (Real.pi / 2) * ((2 * x + 1) * xi i ^ 2) =
        (a * (2 * x + 1)^2) / (2 * (2 * x + 2)) := by
      dsimp [a]
      field_simp (disch := positivity)
    rw [hrew, div_le_iff₀ (by positivity), one_mul] at hhi
    have hcomp : 2 * (2 * x + 2) * x ≤ (2 * x + 1)^2 := by nlinarith
    have hscaled := (mul_le_mul_of_nonneg_left hcomp ha).trans hhi
    have hcancel : (a * x) * (2 * (2 * x + 2)) ≤ 1 * (2 * (2 * x + 2)) := by
      linear_combination hscaled
    rw [inv_eq_one_div, le_div_iff₀ hx]
    exact (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * (2 * x + 2))).mp hcancel

/-- A logarithmic increment is between the reciprocals at its two endpoints. -/
private theorem log_succ_sub_log_bounds {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x ∧
      Real.log (x + 1) - Real.log x ≤ x⁻¹ := by
  have hx1 : 0 < x + 1 := by positivity
  have hratio : 0 < (x + 1) / x := div_pos hx1 hx
  have hlog := Real.log_div hx1.ne' hx.ne'
  rw [← hlog]
  constructor
  · convert Real.one_sub_inv_le_log_of_pos hratio using 1
    field_simp (disch := positivity)
    ring
  · convert Real.log_le_sub_one_of_pos hratio using 1
    field_simp (disch := positivity)
    ring

/-- On a positive half-open interval, the scaled square sum differs from the
logarithmic increment by the telescoping difference of reciprocals. -/
private theorem pi_mul_tail_sub_log_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    |Real.pi * (∑ i ∈ Finset.Ico m n, xi i ^ 2) - (Real.log n - Real.log m)| ≤
      (m : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
  have hlog : (∑ i ∈ Finset.Ico m n, (Real.log (i + 1 : ℕ) - Real.log i)) =
      Real.log n - Real.log m :=
    Finset.sum_Ico_sub (f := fun i : ℕ => Real.log i) hmn
  calc
    _ = |∑ i ∈ Finset.Ico m n, (Real.pi * xi i ^ 2 -
        (Real.log (i + 1 : ℕ) - Real.log i))| := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hlog]
    _ ≤ ∑ i ∈ Finset.Ico m n, |Real.pi * xi i ^ 2 -
        (Real.log (i + 1 : ℕ) - Real.log i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Ico m n, ((i : ℝ)⁻¹ - ((i : ℝ) + 1)⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := hm.trans_le (Finset.mem_Ico.mp hi).1
      obtain ⟨hxl, hxu⟩ := pi_mul_xi_sq_bounds i hi'
      obtain ⟨hll, hlu⟩ := log_succ_sub_log_bounds (by exact_mod_cast hi' : 0 < (i : ℝ))
      push_cast
      exact abs_le.mpr ⟨by linarith only [hxl, hlu], by linarith only [hxu, hll]⟩
    _ = _ := by
      convert Finset.sum_Ico_sub (f := fun i : ℕ => -((i : ℝ)⁻¹)) hmn using 1
      · apply Finset.sum_congr rfl
        intro i _
        push_cast
        ring
      · ring

/-- The doubling difference lies within `9/n` of `(2/π) log 2` for every size at least two.
The estimate uses finite Wallis bounds and thus applies to both parities. -/
theorem double_difference_estimate (n : ℕ) (hn : 2 ≤ n) :
    |explicitPositiveValue (2 * n) - explicitPositiveValue n -
      (2 / Real.pi) * Real.log 2| ≤ 9 / (n : ℝ) := by
  let m := n / 2
  let c : ℝ := 2 / Real.pi
  let tail : ℝ := ∑ i ∈ Finset.Ico m n, xi i ^ 2
  let middle := if Odd n then xi m ^ 2 else 0
  have hm : 0 < m := by dsimp [m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 ≤ c := div_nonneg (by norm_num) Real.pi_pos.le
  have hc1 : c ≤ 1 := (div_le_one Real.pi_pos).2 Real.two_le_pi
  have hdouble : explicitPositiveValue (2 * n) - explicitPositiveValue n =
      2 * tail - middle := by
    rw [explicit_positive_value_even, explicitPositiveValue]
    change 2 * (∑ i ∈ Finset.range n, xi i ^ 2) -
      (2 * (∑ i ∈ Finset.range m, xi i ^ 2) + middle) = 2 * tail - middle
    dsimp [tail]
    rw [Finset.sum_Ico_eq_sub _ hmn]
    ring
  have htail : |2 * tail - c * (Real.log n - Real.log m)| ≤ (m : ℝ)⁻¹ := by
    calc
      _ = |c * (Real.pi * tail - (Real.log n - Real.log m))| := by
        congr 1
        dsimp [c]
        field_simp [Real.pi_ne_zero]
      _ = c * |Real.pi * tail - (Real.log n - Real.log m)| := by
        rw [abs_mul, abs_of_nonneg hc]
      _ ≤ c * ((m : ℝ)⁻¹ - (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (pi_mul_tail_sub_log_le hm hmn) hc
      _ ≤ c * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hc
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hc1
  have hmiddle : |middle| ≤ (m : ℝ)⁻¹ := by
    calc
      _ ≤ 1 / ((m : ℝ) + 1) := by
        by_cases h : Odd n
        · simpa only [middle, h, ite_true, abs_of_nonneg (sq_nonneg (xi m))]
            using xi_sq_le_inv_succ m
        · simp only [middle, h, ite_false, abs_zero]
          positivity
      _ ≤ _ := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le hmR (by linarith)
  have hlogEq : Real.log n - Real.log m - Real.log 2 =
      Real.log ((n : ℝ) / (2 * (m : ℝ))) := by
    rw [Real.log_div hnR.ne' (by positivity), Real.log_mul (by norm_num) hmR.ne']
    ring
  have hge : 2 * (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 2 * m ≤ n by dsimp [m]; omega)
  have hle : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * m + 1 by dsimp [m]; omega)
  have hratio : 1 ≤ (n : ℝ) / (2 * (m : ℝ)) := by
    simpa using (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr (by simpa using hge)
  have hlog : |c * (Real.log n - Real.log m - Real.log 2)| ≤ (m : ℝ)⁻¹ := by
    rw [hlogEq, abs_mul, abs_of_nonneg hc, abs_of_nonneg (Real.log_nonneg hratio)]
    calc
      _ ≤ c * ((n : ℝ) / (2 * (m : ℝ)) - 1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by positivity)) hc
      _ ≤ c * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (div_le_div_of_nonneg_right hle
          (by positivity)) 1) hc
      _ = c * (1 / (2 * (m : ℝ))) := by
        congr 1
        field_simp (disch := positivity)
        ring
      _ ≤ c * (m : ℝ)⁻¹ := by
        rw [inv_eq_one_div]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hmR (by linarith)) hc
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hc1
  let a := 2 * tail - c * (Real.log n - Real.log m)
  let b := c * (Real.log n - Real.log m - Real.log 2)
  change |explicitPositiveValue (2 * n) - explicitPositiveValue n - c * Real.log 2| ≤ _
  rw [hdouble, show 2 * tail - middle - c * Real.log 2 = a + b + (-middle) by
    dsimp [a, b]; ring]
  have hab : |a + b + (-middle)| ≤ |a| + |b| + |middle| := by
    simpa only [abs_neg] using (abs_add_le (a + b) (-middle)).trans
      (add_le_add_left (abs_add_le a b) |(-middle)|)
  calc
    _ ≤ 3 * (m : ℝ)⁻¹ := by linarith only [hab, htail, hlog, hmiddle]
    _ ≤ _ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hmR hnR]
      have hn3 : (n : ℝ) ≤ 3 * (m : ℝ) := by
        exact_mod_cast (show n ≤ 3 * m by dsimp [m] at *; omega)
      linarith only [hn3]

/-- The doubling difference in [ChildsLee2008], p. 12, is
`(2/π) log 2 + O(1/n)` at natural sizes tending to infinity. -/
theorem double_difference_is_big_o :
    (fun n : ℕ => explicitPositiveValue (2 * n) - explicitPositiveValue n -
      (2 / Real.pi) * Real.log 2) =O[Filter.atTop] (fun n : ℕ => ((n : ℝ))⁻¹) := by
  apply Asymptotics.IsBigO.of_bound 9
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg,
    div_eq_mul_inv] using double_difference_estimate n hn

end Qatlib.Papers.AdversarySrch07.AdversarySdp
