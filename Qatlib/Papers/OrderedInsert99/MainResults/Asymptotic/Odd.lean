/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic.Cotangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Harmonic comparison for the odd denominators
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



theorem odd_identity (n : ℕ) :
    (∑ j ∈ range n, (2*(j:ℝ)+1)⁻¹) = (harmonic (2*n):ℝ) - (harmonic n:ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show 2*(n+1) = 2*n+1+1 by omega, harmonic_succ, harmonic_succ (2*n),
      harmonic_succ n]
    push_cast
    rw [show 2*(n:ℝ)+1+1 = 2*(n+1) by ring, mul_inv]
    ring

/-- Signed remainder after subtracting the logarithm and Euler's constant. -/
def excess (n : ℕ) : ℝ := harmonic n - log (n:ℝ) - eulerMascheroniConstant

theorem excess_pos (hn : 0 < n) : 0 < excess n := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [Real.eulerMascheroniSeq', ite_eq_right hn.ne'] at h
  exact sub_pos.mpr h

theorem excess_le (hn : 0 < n) : excess n ≤ (n:ℝ)⁻¹ := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  rw [Real.eulerMascheroniSeq] at h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (n+1:ℝ)/n)
  rw [Real.log_div (by positivity) hn'.ne', add_div, div_self hn'.ne', one_div] at hl
  unfold excess
  linarith

/-- Sharp enough for the O(1/n) estimate: the two harmonic remainders
are both in an interval of length 1/n. -/
theorem tail (hn : 0 < n) : |2*excess (2*n) - excess n| ≤ (n:ℝ)⁻¹ := by
  have h := excess_le (show 0 < 2*n by omega)
  push_cast at h
  rw [mul_inv] at h
  have h₂ := excess_pos (show 0 < 2*n by omega)
  exact abs_le.mpr (by constructor <;> linarith only [h, h₂, excess_pos hn, excess_le hn])

theorem singular_bound (hn : 0 < n) :
    |(4/pi) * (∑ j ∈ range n, (2*(j:ℝ)+1)⁻¹) -
      (2/pi)*(log n + eulerMascheroniConstant + 2*log 2)| ≤ (2/pi)*(n:ℝ)⁻¹ := by
  have he := mul_le_mul_of_nonneg_left (tail hn) (by positivity : 0 ≤ 2/pi)
  rw [← abs_of_pos (show 0 < 2/pi by positivity)] at he
  rw [← abs_mul, abs_of_pos (show 0 < 2/pi by positivity)] at he
  unfold excess at he
  push_cast at he
  rw [Real.log_mul (by norm_num) (by positivity)] at he
  rw [odd_identity]
  convert he using 2
  ring

end Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic
