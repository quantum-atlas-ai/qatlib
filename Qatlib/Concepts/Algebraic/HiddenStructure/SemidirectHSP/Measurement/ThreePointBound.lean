/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic

/-!
# Three-point success bound

Reduces a three-coordinate inequality to polynomial identities and proves
the resulting gap and boundary estimates.
-/

@[expose] public section

namespace Qatlib.Concepts.SemidirectHSP.ThreePointBound

/-- Zsq identity. -/
theorem zsq_identity (w0 w1 w2 : ℝ) (h : w0 + w1 + w2 = 1) :
    (w0 - (w1 + w2) / 2) ^ 2 + (3 / 4) * (w1 - w2) ^ 2
      = (3 / 2) * ((w0 - 1 / 3) ^ 2 + (w1 - 1 / 3) ^ 2 + (w2 - 1 / 3) ^ 2) := by
  nlinarith [h, sq_nonneg (w0 + w1 + w2), sq_nonneg (w1 - w2), sq_nonneg (w0 - 1 / 3)]

/-- Gap identity. -/
theorem gap_identity (a0 a1 a2 : ℝ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) :
    3 - (a0 + a1 + a2) ^ 2 = 2 * (1 - (a0 * a1 + a0 * a2 + a1 * a2)) := by
  nlinarith [h]

/-- Reduction identity. -/
theorem reduction_identity (a0 a1 a2 : ℝ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) :
    3 - (a0 + a1 + a2) ^ 2
        - 2 * ((a0 ^ 2 - 1 / 3) ^ 2 + (a1 ^ 2 - 1 / 3) ^ 2 + (a2 ^ 2 - 1 / 3) ^ 2)
      = 2 * (4 / 3 - (a0 ^ 4 + a1 ^ 4 + a2 ^ 4)
              - (a0 * a1 + a0 * a2 + a1 * a2)) := by
  nlinarith [h, sq_nonneg (a0 ^ 2 - 1 / 3), sq_nonneg (a1 ^ 2 - 1 / 3),
    sq_nonneg (a2 ^ 2 - 1 / 3)]

/-- St identity. -/
theorem st_eq (s t : ℝ) (hs : s ^ 2 = 2 / 3) (ht : t ^ 2 = 1 / 6)
    (hs0 : 0 < s) (ht0 : 0 < t) : s * t = 1 / 3 := by
  have h2 : (s * t) ^ 2 = 1 / 9 := by rw [mul_pow, hs, ht]; norm_num
  nlinarith [h2, mul_pos hs0 ht0]

/-- G point. -/
theorem G_point (s t : ℝ) (hs : s ^ 2 = 2 / 3) (ht : t ^ 2 = 1 / 6)
    (hs0 : 0 < s) (ht0 : 0 < t) :
    1 - (s + t + t) ^ 2 / 3 = 1 / 9 := by
  have hst : s * t = 1 / 3 := st_eq s t hs ht hs0 ht0
  nlinarith [hs, ht, hst, sq_nonneg (s + 2 * t)]

/-- Halfz point. -/
theorem halfz_point : (1 / 2 : ℝ) * (1 / 4) = 1 / 8 := by norm_num

/-- Lam3 value. -/
theorem lam3_value : (1 / 2 : ℝ) * (1 / 4) / (1 / 9) = 9 / 8 := by norm_num

/-- Gap 1 72. -/
theorem gap_1_72 : (1 / 8 : ℝ) - 1 / 9 = 1 / 72 := by norm_num

/-- Lam3 gt one. -/
theorem lam3_gt_one : ¬ ((1 / 9 : ℝ) ≥ (1 / 4) / 2) := by norm_num

/-- Lam3 upper bound of h. -/
theorem lam3_le_of_h (a0 a1 a2 : ℝ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1)
    (hh : a0 ^ 4 + a1 ^ 4 + a2 ^ 4 + (a0 * a1 + a0 * a2 + a1 * a2) ≤ 4 / 3) :
    2 * ((a0 ^ 2 - 1 / 3) ^ 2 + (a1 ^ 2 - 1 / 3) ^ 2 + (a2 ^ 2 - 1 / 3) ^ 2)
      ≤ 3 - (a0 + a1 + a2) ^ 2 := by
  have hred := reduction_identity a0 a1 a2 h
  nlinarith [hred, hh]

/-- H boundary. -/
theorem h_boundary (a1 a2 : ℝ) (h : a1 ^ 2 + a2 ^ 2 = 1) :
    a1 ^ 4 + a2 ^ 4 + a1 * a2 ≤ 9 / 8 := by
  have h4 : a1 ^ 4 + a2 ^ 4 = 1 - 2 * (a1 * a2) ^ 2 := by nlinarith [h]
  nlinarith [h4, sq_nonneg (a1 * a2 - 1 / 4)]

/-- Square identity s. -/
theorem sq_identity_s (s : ℝ) :
    (1 / 3 + 3 * s - 6 * s ^ 2) ^ 2 - 4 * s * (1 - 2 * s)
      = ((6 * s - 1) * (3 * s - 1)) ^ 2 / 9 := by
  ring

/-- R nonnegativity. -/
theorem R_nonneg (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : 0 ≤ 1 / 3 + 3 * s - 6 * s ^ 2 := by
  nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * s)]

/-- H two equal. -/
theorem h_two_equal (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 2 * p ^ 2 + q ^ 2 = 1) :
    2 * p ^ 4 + q ^ 4 + p ^ 2 + 2 * (p * q) ≤ 4 / 3 := by
  have hs0 : 0 ≤ p ^ 2 := sq_nonneg p
  have hs1 : p ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg q]
  have hq2 : q ^ 2 = 1 - 2 * p ^ 2 := by linarith
  have hR : 0 ≤ 1 / 3 + 3 * p ^ 2 - 6 * (p ^ 2) ^ 2 := R_nonneg (p ^ 2) hs0 hs1
  have hkey : ((6 * p ^ 2 - 1) * (3 * p ^ 2 - 1)) ^ 2 / 9
      = (1 / 3 + 3 * p ^ 2 - 6 * (p ^ 2) ^ 2) ^ 2 - 4 * p ^ 2 * (1 - 2 * p ^ 2) :=
    (sq_identity_s (p ^ 2)).symm
  have hsq : 0 ≤ ((6 * p ^ 2 - 1) * (3 * p ^ 2 - 1)) ^ 2 / 9 := by positivity
  have hpq : 0 ≤ 2 * (p * q) := by positivity

  have hsq2 : (2 * (p * q)) ^ 2 = 4 * p ^ 2 * (1 - 2 * p ^ 2) := by
    nlinarith [hq2, sq_nonneg (2 * (p * q)), sq_nonneg q]
  have hmain : 2 * (p * q) ≤ 1 / 3 + 3 * p ^ 2 - 6 * (p ^ 2) ^ 2 := by
    nlinarith [hkey, hsq, hR, hsq2, hpq, sq_nonneg (1 / 3 + 3 * p ^ 2 - 6 * (p ^ 2) ^ 2 - 2 * (p * q))]
  nlinarith [hmain, hq2]

/-- Three distinct impossible. -/
theorem three_distinct_impossible (a0 a1 a2 lam S : ℝ)
    (h0 : 0 < a0) (h1 : 0 < a1) (h2 : 0 < a2)
    (d01 : a0 ≠ a1) (d02 : a0 ≠ a2) (d12 : a1 ≠ a2)
    (e0 : 4 * a0 ^ 3 - (1 + 2 * lam) * a0 + S = 0)
    (e1 : 4 * a1 ^ 3 - (1 + 2 * lam) * a1 + S = 0)
    (e2 : 4 * a2 ^ 3 - (1 + 2 * lam) * a2 + S = 0) : False := by
  have hd01 : 4 * (a0 ^ 3 - a1 ^ 3) - (1 + 2 * lam) * (a0 - a1) = 0 := by linarith [e0, e1]
  have f01 : (a0 - a1) * (4 * (a0 ^ 2 + a0 * a1 + a1 ^ 2) - (1 + 2 * lam)) = 0 := by
    nlinarith [hd01]
  have k01 : 4 * (a0 ^ 2 + a0 * a1 + a1 ^ 2) = 1 + 2 * lam := by
    rcases mul_eq_zero.mp f01 with h | h
    · exact absurd (sub_eq_zero.mp h) d01
    · linarith
  have hd12 : 4 * (a1 ^ 3 - a2 ^ 3) - (1 + 2 * lam) * (a1 - a2) = 0 := by linarith [e1, e2]
  have f12 : (a1 - a2) * (4 * (a1 ^ 2 + a1 * a2 + a2 ^ 2) - (1 + 2 * lam)) = 0 := by
    nlinarith [hd12]
  have k12 : 4 * (a1 ^ 2 + a1 * a2 + a2 ^ 2) = 1 + 2 * lam := by
    rcases mul_eq_zero.mp f12 with h | h
    · exact absurd (sub_eq_zero.mp h) d12
    · linarith
  have hd : a0 ^ 2 + a0 * a1 = a1 * a2 + a2 ^ 2 := by linarith [k01, k12]
  have hfac : (a0 - a2) * (a0 + a1 + a2) = 0 := by nlinarith [hd]
  have hsum : a0 + a1 + a2 = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) d02
    · exact h
  linarith

/-- H upper bound of cases. -/
theorem h_le_of_cases (a0 a1 a2 : ℝ)
    (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1)
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (hc : a0 = a1 ∨ a1 = a2 ∨ a0 = a2 ∨ a0 = 0 ∨ a1 = 0 ∨ a2 = 0) :
    a0 ^ 4 + a1 ^ 4 + a2 ^ 4 + (a0 * a1 + a0 * a2 + a1 * a2) ≤ 4 / 3 := by
  rcases hc with rfl | rfl | h02 | rfl | rfl | rfl
  · have hc' : 2 * a0 ^ 2 + a2 ^ 2 = 1 := by linarith
    have := h_two_equal a0 a2 h0 h2 hc'
    linarith
  · have hc' : 2 * a1 ^ 2 + a0 ^ 2 = 1 := by nlinarith [h]
    have := h_two_equal a1 a0 h1 h0 hc'
    linarith
  · subst h02
    have hc' : 2 * a0 ^ 2 + a1 ^ 2 = 1 := by nlinarith [h]
    have := h_two_equal a0 a1 h0 h1 hc'
    linarith
  · have hb := h_boundary a1 a2 (by linarith : a1 ^ 2 + a2 ^ 2 = 1)
    linarith
  · have hb := h_boundary a0 a2 (by linarith : a0 ^ 2 + a2 ^ 2 = 1)
    linarith
  · have hb := h_boundary a0 a1 (by linarith : a0 ^ 2 + a1 ^ 2 = 1)
    linarith

end Qatlib.Concepts.SemidirectHSP.ThreePointBound
