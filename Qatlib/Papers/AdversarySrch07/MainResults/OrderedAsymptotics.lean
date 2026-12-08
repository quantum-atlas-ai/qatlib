/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.DoublingEstimate
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Qatlib.Papers.AdversarySrch07.MainResults.LandauConstant

@[expose] public section

/-!
# Asymptotics of the nonnegative ordered-search value

For both parities, the explicit optimum in [ChildsLee2008], Theorem 1, equals
`(2 / π) * (log n + γ + log 8)` up to a reciprocal-size error. Subtracting
the harmonic part before taking the generating-function limit gives a direct
finite remainder estimate for Corollary 5.
-/

set_option autoImplicit false

open Filter Finset
open scoped Asymptotics BigOperators
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.AdversarySdp
open Qatlib.Papers.AdversarySrch07.MainResults.LandauTail
open Qatlib.Papers.AdversarySrch07.MainResults.LandauConstant

namespace Qatlib.Papers.AdversarySrch07.MainResults.OrderedAsymptotics

/-- The zero reciprocal contributes nothing to the sum ending at index `k`. -/
private theorem sum_inv_range_succ_eq_harmonic (k : ℕ) :
    (∑ i ∈ range (k + 1), (i : ℝ)⁻¹) = (harmonic k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]

/-- The two Euler--Mascheroni sequences bound the error of the truncated harmonic sum. -/
private theorem harmonic_pred_error {m : ℕ} (hm : 0 < m) :
    -(m : ℝ)⁻¹ ≤ (harmonic (m - 1) : ℝ) - Real.log (m : ℝ) - Real.eulerMascheroniConstant ∧
      (harmonic (m - 1) : ℝ) - Real.log (m : ℝ) - Real.eulerMascheroniConstant ≤ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hlo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant k
  have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (k + 1)
  unfold Real.eulerMascheroniSeq at hlo
  rw [Real.eulerMascheroniSeq', ite_eq_right (Nat.succ_ne_zero k), harmonic_succ,
    Rat.cast_add, Rat.cast_inv, Rat.cast_natCast] at hhi
  rw [Nat.succ_sub_one, Nat.cast_succ]
  simp only [Nat.cast_add, Nat.cast_one] at hhi
  constructor <;> linarith only [hhi, hlo]

/-- The logarithmic approximation of the length-`m` sum of squares has error at most
`1 / m` after scaling by π. -/
private theorem scaled_partial_squares_log_error {m : ℕ} (hm : 0 < m) :
    |Real.pi * (∑ i ∈ range m, xi i ^ 2) -
      (Real.log (m : ℝ) + Real.eulerMascheroniConstant + Real.log 16)| ≤ (m : ℝ)⁻¹ := by
  have hsum : regularizedSum m =
      Real.pi * (∑ i ∈ range m, xi i ^ 2) - (harmonic (m - 1) : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    unfold regularizedSum regularizedCoefficient
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_inv_range_succ_eq_harmonic,
      Nat.succ_sub_one]
  have htail := regularized_error hm
  rw [hsum, finite_part_eq_log_sixteen] at htail
  obtain ⟨hlo, hhi⟩ := harmonic_pred_error hm
  exact abs_le.mpr ⟨by linarith only [hlo, htail.1], by linarith only [hhi, htail.2]⟩

/-- Rewriting the logarithm at size `2 * m` changes the constant from `log 8` to
`log 16`. -/
private theorem log_even_shift {m : ℕ} (hm : 0 < m) :
    Real.log ((2 * m : ℕ) : ℝ) + Real.log 8 = Real.log (m : ℝ) + Real.log 16 := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm : 0 < (m : ℝ)).ne'
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hm']
  have h : Real.log 2 + Real.log 8 = Real.log 16 := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (8 : ℝ) ≠ 0)]
    norm_num
  linarith only [h]

/-- One unit of logarithmic growth at a positive real number costs at most its reciprocal. -/
private theorem log_succ_increment {x : ℝ} (hx : 0 < x) :
    0 ≤ Real.log (x + 1) - Real.log x ∧
      Real.log (x + 1) - Real.log x ≤ x⁻¹ := by
  refine ⟨sub_nonneg.mpr (Real.log_le_log hx (by linarith)), ?_⟩
  rw [← Real.log_div (by positivity) hx.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity : 0 < (x + 1) / x)).trans_eq ?_
  field_simp
  ring

/-- At even size, the scaled error is exactly the error of the partial sum of squares. -/
private theorem scaled_even_log_error {m : ℕ} (hm : 0 < m) :
    |(Real.pi / 2) * explicitPositiveValue (2 * m) -
      (Real.log ((2 * m : ℕ) : ℝ) + Real.eulerMascheroniConstant + Real.log 8)| ≤
      (m : ℝ)⁻¹ := by
  have heq : (Real.pi / 2) * explicitPositiveValue (2 * m) -
      (Real.log ((2 * m : ℕ) : ℝ) + Real.eulerMascheroniConstant + Real.log 8) =
      Real.pi * (∑ i ∈ range m, xi i ^ 2) -
        (Real.log (m : ℝ) + Real.eulerMascheroniConstant + Real.log 16) := by
    rw [explicit_positive_value_even]
    linear_combination -(log_even_shift hm)
  rw [heq]
  exact scaled_partial_squares_log_error hm

/-- At odd size, the added middle square and the logarithmic increment are each at
most half the reciprocal truncation index in the scaled expression. -/
private theorem scaled_odd_log_error {m : ℕ} (hm : 0 < m) :
    |(Real.pi / 2) * explicitPositiveValue (2 * m + 1) -
      (Real.log ((2 * m + 1 : ℕ) : ℝ) + Real.eulerMascheroniConstant + Real.log 8)| ≤
      (3 / 2) * (m : ℝ)⁻¹ := by
  have heq : (Real.pi / 2) * explicitPositiveValue (2 * m + 1) -
      (Real.log ((2 * m + 1 : ℕ) : ℝ) + Real.eulerMascheroniConstant + Real.log 8) =
      (Real.pi * (∑ i ∈ range m, xi i ^ 2) -
        (Real.log (m : ℝ) + Real.eulerMascheroniConstant + Real.log 16)) +
        (Real.pi / 2) * xi m ^ 2 -
        (Real.log ((2 * m + 1 : ℕ) : ℝ) - Real.log ((2 * m : ℕ) : ℝ)) := by
    rw [explicit_positive_value_odd]
    linear_combination -(log_even_shift hm)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog := log_succ_increment (x := 2 * (m : ℝ)) (by positivity)
  have hhalf : (2 * (m : ℝ))⁻¹ = (m : ℝ)⁻¹ / 2 := by rw [mul_inv]; ring
  rw [hhalf] at hlog
  have hlog' : 0 ≤ Real.log ((2 * m + 1 : ℕ) : ℝ) - Real.log ((2 * m : ℕ) : ℝ) ∧
      Real.log ((2 * m + 1 : ℕ) : ℝ) - Real.log ((2 * m : ℕ) : ℝ) ≤ (m : ℝ)⁻¹ / 2 := by
    exact_mod_cast hlog
  have hmid0 : 0 ≤ (Real.pi / 2) * xi m ^ 2 := by positivity
  have hmid1 : (Real.pi / 2) * xi m ^ 2 ≤ (m : ℝ)⁻¹ / 2 := by
    calc
      _ = (Real.pi * xi m ^ 2) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (pi_mul_xi_sq_bounds m hm).2 (by norm_num)
  obtain ⟨hlo, hhi⟩ := abs_le.mp (scaled_partial_squares_log_error hm)
  rw [heq, abs_le]
  constructor <;> linarith only [hlo, hhi, hmid0, hmid1, hlog'.1, hlog'.2]

/-- For every size at least two, the absolute error in the logarithmic formula of
[ChildsLee2008], Corollary 5, is at most `9 / (π * n)`. -/
theorem explicit_positive_value_log_error {n : ℕ} (hn : 2 ≤ n) :
    |explicitPositiveValue n -
      (2 / Real.pi) * (Real.log (n : ℝ) + Real.eulerMascheroniConstant + Real.log 8)| ≤
      (9 / Real.pi) * (n : ℝ)⁻¹ := by
  let m := n / 2
  have hm : 0 < m := by dsimp [m]; omega
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm : (n : ℝ) ≤ 3 * (m : ℝ) := by
    exact_mod_cast (show n ≤ 3 * m by dsimp [m]; omega)
  have hscaled : |(Real.pi / 2) * explicitPositiveValue n -
      (Real.log (n : ℝ) + Real.eulerMascheroniConstant + Real.log 8)| ≤
      (3 / 2) * (m : ℝ)⁻¹ := by
    by_cases h : n % 2 = 0
    · have he : n = 2 * m := by dsimp [m]; omega
      rw [he]
      calc
        _ ≤ (m : ℝ)⁻¹ := scaled_even_log_error hm
        _ ≤ _ := by linarith only [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) m)]
    · have ho : n = 2 * m + 1 := by dsimp [m]; omega
      rw [ho]
      exact scaled_odd_log_error hm
  have hbound : (3 / 2 : ℝ) * (m : ℝ)⁻¹ ≤ (9 / 2) * (n : ℝ)⁻¹ := by
    calc
      _ = (9 / 2 : ℝ) * (3 * (m : ℝ))⁻¹ := by rw [mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ hn' hnm) (by norm_num)
  have hmul : explicitPositiveValue n -
      (2 / Real.pi) * (Real.log (n : ℝ) + Real.eulerMascheroniConstant + Real.log 8) =
      (2 / Real.pi) * ((Real.pi / 2) * explicitPositiveValue n -
        (Real.log (n : ℝ) + Real.eulerMascheroniConstant + Real.log 8)) := by
    field_simp [Real.pi_ne_zero]
  rw [hmul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi)]
  calc
    _ ≤ (2 / Real.pi) * ((9 / 2) * (n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (hscaled.trans hbound) (by positivity)
    _ = _ := by ring

/-- The nonnegative ordered-search value has the logarithm, Euler--Mascheroni term,
and additive constant with the reciprocal-size remainder of [ChildsLee2008], Corollary 5. -/
theorem explicit_positive_value_log_isBigO :
    (fun n : ℕ => explicitPositiveValue n -
      (2 / Real.pi) * (Real.log (n : ℝ) + Real.eulerMascheroniConstant + Real.log 8))
      =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  refine Asymptotics.isBigO_iff.2 ⟨9 / Real.pi, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))]
    using explicit_positive_value_log_error hn

end Qatlib.Papers.AdversarySrch07.MainResults.OrderedAsymptotics
