/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Radius of the rational reconstruction window

[RieffelPolak2014], first paperback, §8.2.2 p. 166 and Box 8.1 p. 167.
The uniqueness sentence doubles the radius supplied by the preceding
nearest-grid calculation. An ambiguous dyadic readout obeys the stated
modulus and register-size constraints. The half-radius works at every
modulus, even with closed endpoints.
-/

@[expose] public section

namespace Qatlib.Papers.RieffelPolak14

/-- The printed radius accepts both 1/19 and 1/20 at readout 26 of 512,
with M=21. The nearer fraction even lies within half a grid step. -/
theorem ambiguous_dyadic_readout :
    21 ^ 2 ≤ 2 ^ 9 ∧ 2 ^ 9 < 2 * 21 ^ 2 ∧ 19 < 21 ∧ 20 < 21 ∧
    (1 / 19 : ℚ) ≠ 1 / 20 ∧
    |(26 / 512 : ℚ) - 1 / 19| < 1 / 21 ^ 2 ∧
    |(26 / 512 : ℚ) - 1 / 20| < 1 / 21 ^ 2 ∧
    |(26 / 512 : ℚ) - 1 / 20| < 1 / (2 * 512) := by
  norm_num

/-- Distinct fractions with positive denominators strictly below M are
separated by more than 1/M². The fractions need not be reduced. -/
theorem denominator_separation {M q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hqM : q < M) (hsM : s < M) (p r : ℤ)
    (hne : (p : ℝ) / q ≠ (r : ℝ) / s) :
    1 / (M : ℝ) ^ 2 < |(p : ℝ) / q - (r : ℝ) / s| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hm : (0 : ℝ) < M := by exact_mod_cast hq.trans hqM
  have hz : p * (s : ℤ) - r * q ≠ 0 := by
    intro h
    apply hne
    apply (div_eq_div_iff hq'.ne' hs'.ne').mpr
    exact_mod_cast sub_eq_zero.mp h
  have hdet : (1 : ℝ) ≤ |(p : ℝ) * s - r * q| := by exact_mod_cast Int.one_le_abs hz
  have hprod : (q : ℝ) * s < (M : ℝ) ^ 2 := by
    rw [sq]
    exact (mul_lt_mul_of_pos_right (by exact_mod_cast hqM : (q : ℝ) < M) hs').trans
      (mul_lt_mul_of_pos_left (by exact_mod_cast hsM : (s : ℝ) < M) hm)
  rw [div_sub_div _ _ hq'.ne' hs'.ne', abs_div, abs_of_pos (mul_pos hq' hs')]
  rw [mul_comm (q : ℝ) (r : ℝ)]
  exact (one_div_lt_one_div_of_lt (mul_pos hq' hs') hprod).trans_le
    (div_le_div_of_nonneg_right hdet (mul_nonneg hq'.le hs'.le))

/-- At the corrected half-radius there is at most one fraction as a
rational value, including when both error inequalities are non-strict. -/
theorem half_radius_unique {M q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hqM : q < M) (hsM : s < M) (p r : ℤ) (x : ℝ)
    (hp : |(p : ℝ) / q - x| ≤ 1 / (2 * (M : ℝ) ^ 2))
    (hr : |(r : ℝ) / s - x| ≤ 1 / (2 * (M : ℝ) ^ 2)) :
    (p : ℝ) / q = (r : ℝ) / s := by
  by_contra h
  have sep := denominator_separation hq hs hqM hsM p r h
  have tri := abs_sub_le ((p : ℝ) / q) x ((r : ℝ) / s)
  rw [abs_sub_comm x] at tri
  have twice : 1 / (2 * (M : ℝ) ^ 2) + 1 / (2 * (M : ℝ) ^ 2) = 1 / (M : ℝ) ^ 2 := by ring
  linarith

/-- For the smallest binary Fourier register that resolves M², its size
obeys the strict upper bound in §8.2.2. Together with the residue register
it uses at most three times the ceiling binary logarithm of M data qubits. -/
theorem period_register_width (M : ℕ) (hM : 1 < M) :
    let n := Nat.clog 2 (M ^ 2)
    let m := Nat.clog 2 M
    M ^ 2 ≤ 2 ^ n ∧ 2 ^ n < 2 * M ^ 2 ∧ n + m ≤ 3 * m := by
  have hs : 1 < M ^ 2 := by nlinarith
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (M ^ 2)
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hs
  rw [Nat.pred_eq_sub_one] at hp
  have hpos : 0 < Nat.clog 2 (M ^ 2) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using hs)
  have hnext : Nat.clog 2 (M ^ 2) = Nat.clog 2 (M ^ 2) - 1 + 1 := by omega
  have hlt : 2 ^ Nat.clog 2 (M ^ 2) < 2 * M ^ 2 := by
    conv_lhs => rw [hnext, pow_succ]
    omega
  have hr := Nat.le_pow_clog (by decide : 1 < 2) M
  have hw : Nat.clog 2 (M ^ 2) ≤ 2 * Nat.clog 2 M := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left hr _
  exact ⟨hn, hlt, by omega⟩

end Qatlib.Papers.RieffelPolak14
