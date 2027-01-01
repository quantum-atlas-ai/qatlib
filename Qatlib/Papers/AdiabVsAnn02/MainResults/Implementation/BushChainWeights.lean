/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushExpansion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial weight variations at both ends of a chain link

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}

/-- A common positive weight at any real coordinate. -/
def weightAt (x : ℝ) := 1+|x|

/-- A fixed power of this weight dominates its lower powers. -/
theorem weight_ge (x : ℝ) : 1 ≤ weightAt x := le_add_of_nonneg_right (abs_nonneg _)

/-- Each weight is positive. -/
theorem weight_pos (x : ℝ) : 0 < weightAt x := zero_lt_one.trans_le (weight_ge _)

/-- Variation of the weight itself never exceeds the step. -/
theorem weight_step (h : |y-x| ≤ d) : |weightAt y-weightAt x| ≤ d := by
  rw [weightAt,weightAt,add_sub_add_left_eq_sub]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans h

/-- One difference of a polynomial weight costs a single mesh step and
a constant depending only on the degree. Either orientation may be used. -/
theorem polynomial_step (k : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hv : |x-y| ≤ d) (hd : d ≤ 1) : |x^k-y^k| ≤ 3^k*d*x^k := by
  have hp := zero_lt_one.trans_le hx
  have hq := zero_lt_one.trans_le hy
  have hm := (abs_nonneg _).trans hv
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    have hh : y ≤ 2*x := by linarith only [(abs_le.mp hv).1,hx,hd]
    have he : x^(k+1)-y^(k+1) = x^k*(x-y)+y*(x^k-y^k) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos hp _),abs_of_pos hq,pow_succ,pow_succ]
    have hb : x^k*d ≤ 3^k*d*x^k*x := by
      have h₁ := one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 3)
      have ht := one_le_mul_of_one_le_of_one_le h₁ hx
      linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (pow_pos hp k).le hm)]
    linarith only [hb,mul_le_mul_of_nonneg_left hv (pow_pos hp k).le,
      mul_le_mul hh ih (abs_nonneg _) (by positivity)]

/-- Summing neighboring charges on a path costs at most twice the nodal sum. -/
theorem charge_ends {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    (∑ i ∈ range n, (a i+a (i+1))) ≤ 2*∑ i ∈ range (n+1), a i := by
  rw [sum_add_distrib,two_mul]
  exact add_le_add (by rw [sum_range_succ]; exact le_add_of_nonneg_right (ha _))
    (by rw [sum_range_succ'];exact le_add_of_nonneg_right (ha _))

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
