/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.LogInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer numerators for finite odd logarithm expansions

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

open ActionValues

/-- Decimal scale used only for checking and accumulating log bounds. -/
def precision : ℕ := 1000000000000000

/-- The scale is strictly positive. -/
theorem precision_pos : 0 < (precision:ℝ) := by norm_num [precision]

/-- Product of the first n odd denominators. -/
def odds : ℕ → ℕ
  | 0 => 1
  | n+1 => odds n*(2*n+1)

/-- Homogenized numerator of the finite sum. -/
def oddNum (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (2*n+1)*q^2*oddNum p q n+p^(2*n+1)*q*odds n

/-- Common denominator at order n. -/
def oddDen (q n : ℕ) := odds n*q^(2*n)

/-- The common denominator cannot vanish. -/
theorem den_pos (hq : 0 < q) (n : ℕ) : 0 < (oddDen q n:ℝ) := by
  have ho : 0 < odds n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n h => rw [odds]; positivity
  unfold oddDen
  positivity

/-- Exact evaluation of the truncation for a rational argument. -/
theorem homogenize (p : ℕ) (hq : 0 < q) (n : ℕ) :
    truncation n ((p:ℝ)/q)*(oddDen q n:ℝ) = (oddNum p q n:ℝ) := by
  have hh : (q:ℝ) ≠ 0 := by positivity
  induction n with
  | zero => simp [truncation,oddNum]
  | succ n ih =>
    have he : truncation (n+1) ((p:ℝ)/q) =
        truncation n ((p:ℝ)/q)+((p:ℝ)/q)^(2*n+1)/(2*(n:ℝ)+1) := by
      rw [truncation,truncation,sum_range_succ]
    rw [he,oddNum,oddDen,odds,show 2*(n+1) = 2*n+2 by omega]
    push_cast
    rw [← ih,oddDen,add_mul,div_pow]
    push_cast
    have hd : 2*(n:ℝ)+1 ≠ 0 := by positivity
    rw [pow_add (q:ℝ) (2*n) 2,pow_succ (q:ℝ) (2*n)]
    field_simp

/-- On the reduced interval the tail of the positive expansion is at most
twice its first omitted power. -/
theorem log_residue (hx : 0 ≤ x) (hu : x ≤ 1/2) (n : ℕ) :
    log ((1+x)/(1-x)) ≤ 2*(truncation n x+2*x^(2*n+1)) := by
  have ht := log_div_le_sum_range_add hx (by linarith only [hu] : x < 1) n
  have hh : 1/2 ≤ 1-x^2 := by nlinarith only [hx,hu]
  have he : x^(2*n+1)/(1-x^2) ≤ 2*x^(2*n+1) := by
    rw [div_le_iff₀ (by linarith only [hh] : 0 < 1-x^2)]
    linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg hx (2*n+1))]
  unfold truncation
  linarith only [he,ht]

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
