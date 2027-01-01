/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.PeakProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Subexponential transfer up to any sublinear peak at the terminal end
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

variable {δ : ℝ}

/-- Near the left boundary the physical spin weight dominates each successive integer. -/
theorem edge_left (h : 2*(i+1) ≤ n) : (i:ℝ)+1 ≤ edge n i := by
  have hh : 2*((i:ℝ)+1) ≤ n := by exact_mod_cast h
  unfold edge
  apply le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)

/-- A segment of length m confined to the left half gains an m! in its denominator. -/
theorem Mode.factorial (h : Mode q n s x) (i m : ℕ) (hi : 2*(i+m) ≤ n) :
    (m.factorial:ℝ)*x (i+m) ≤ (ratioCost q*n)^m*x i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := zero_lt_one.trans_le (ratioCost_one q)
    have hf := (h.ratios (by omega : i+m < n)).1
    have hl : (m:ℝ)+1 ≤ edge n (i+m) :=
      (show (m:ℝ)+1 ≤ ((i+m:ℕ):ℝ)+1 by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]).trans
        (edge_left (by omega))
    have hh := (mul_le_mul_of_nonneg_right hl (h.pos (by omega : i+m+1 ≤ n)).le).trans hf
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,Nat.add_succ]
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m.factorial),
      mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : 0 ≤ ratioCost q*n)]

private theorem power_bound (q n m : ℕ) (hd : 0 < δ) :
    (ratioCost q*n)^m/(m.factorial:ℝ) ≤ (1+ratioCost q/δ)^m*exp (δ*n) := by
  have hp := zero_lt_one.trans_le (ratioCost_one q)
  have he : ratioCost q*n ≤ (1+ratioCost q/δ)*(δ*n) := by
    rw [add_mul,one_mul,← mul_assoc _ δ,div_mul_cancel₀ _ hd.ne']
    exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ ((1+ratioCost q/δ)*(δ*n))^m/(m.factorial:ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp (δ*n) (by positivity) m)
        (by positivity)

/-- A bound that stays valid for fields arbitrarily close to zero.
For fixed tilt its additional logarithmic cost is linear in the rightmost position. -/
theorem Mode.short (h : Mode q n s x) (hij : i ≤ j) (hj : 2*j ≤ n) (hd : 0 < δ) :
    x j ≤ exp (n*(δ+position n j*log (1+ratioCost q/δ)))*x i := by
  have hp := zero_lt_one.trans_le (ratioCost_one q)
  have ht : 1 ≤ 1+ratioCost q/δ := le_add_of_nonneg_right (by positivity)
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) h.1
  have he := h.factorial i (j-i) (by omega)
  rw [Nat.add_sub_of_le hij] at he
  have hz : 0 < ((j-i).factorial:ℝ) := by positivity
  have hu := (power_bound q n (j-i) hd).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (Nat.sub_le j i)) (exp_pos _).le)
  have hh : n*(δ+position n j*log (1+ratioCost q/δ)) =
      j*log (1+ratioCost q/δ)+δ*n := by
    unfold position
    field_simp
    ring
  rw [hh,exp_add,exp_nat_mul,exp_log (zero_lt_one.trans_le ht)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (h.pos (by omega : i ≤ n)).le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hz,mul_comm (x j)]
  exact he

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
