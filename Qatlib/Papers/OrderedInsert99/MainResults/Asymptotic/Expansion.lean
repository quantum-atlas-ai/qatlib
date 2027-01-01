/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic.Odd
public import Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic.Three
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The reciprocal-sine asymptotic with an explicit remainder
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Real (sin cos log eulerMascheroniConstant)
open Set (Ioo Ioc)

variable {n k j : ℕ}


open Filter hiding pi
open Asymptotics

theorem smooth_bound (n : ℕ) [NeZero n] :
    |(∑ j ∈ range n, remainder (mid n j)) / n - (2/pi)*log (2/pi)| ≤
      (2/pi)*(n:ℝ)⁻¹ := by
  have he := mul_le_mul_of_nonneg_left (quadrature n) (by positivity : 0 ≤ 2/pi)
  have hw : (2/pi) * width n = (n:ℝ)⁻¹ := by
    unfold width
    have hn := NeZero.pos n
    field_simp
  rwa [← abs_of_pos (show 0 < 2/pi by positivity), ← abs_mul,
    abs_of_pos (show 0 < 2/pi by positivity), mul_sub, ← mul_assoc, hw, mul_comm (n:ℝ)⁻¹,
    ← div_eq_mul_inv, ← mul_assoc, hw, mul_comm (n:ℝ)⁻¹] at he

theorem combine (n : ℕ) :
    (2/pi)*log (2/pi) + (2/pi)*(log n + eulerMascheroniConstant + 2*log 2) =
      approximation n := by
  have h : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [approximation, Real.log_div (by norm_num) Real.pi_pos.ne',
    Real.log_div (by norm_num) Real.pi_pos.ne', h]
  ring

/-- Equation (2.30), with an explicit error that applies at every positive n. -/
theorem estimate (n : ℕ) [NeZero n] :
    |sinSum n - approximation n| ≤ (4/pi) * (n:ℝ)⁻¹ := by
  have h := (abs_add_le _ _).trans
    (add_le_add (smooth_bound n) (singular_bound (NeZero.pos n)))
  rw [split_sum, ← combine, add_sub_add_comm]
  exact h.trans_eq (by ring)

theorem expansion :
    (fun n : ℕ => sinSum n - approximation n) =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (4/pi) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  exact estimate n

end Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic
