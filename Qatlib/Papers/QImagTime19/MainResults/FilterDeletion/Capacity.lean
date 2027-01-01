/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterDeletion.Neighbors
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A weighted estimate for a forced set of local perturbations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterDeletion

open Finset

variable {ι : Type} [DecidableEq ι] {P Q D E B : Finset ι}
  {i : ι} {a : ι → Finset ι} {d : ℕ} {b : ℝ}
variable {U : Finset ι} {w : ι → ℝ} {X : Finset ι → Finset ι → ℂ}

/-- A weak filter and a bound on the overlap of its support with
the permitted update sequence. The measured root is outside U. -/
structure Weak (U : Finset ι) (a : ι → Finset ι) (w : ι → ℝ) (b : ℝ) : Prop where
  /-- A uniform upper bound on the individual update perturbation. -/
  nonneg : 0 ≤ b
  /-- Keep the reciprocal of the normalized update ratio bounded. -/
  small : b ≤ 1/32
  /-- All weights, including that of the observable, are nonnegative. -/
  weight : ∀ i, 0 ≤ w i
  /-- Only filter labels need the smallness bound. -/
  step : ∀ i ∈ U, w i ≤ b
  /-- The number of neighboring time labels may grow with the number of rounds. -/
  overlap : ∀ i ∈ U, (1+16*b)^(a i).card ≤ 2

/-- Each forced label contributes its norm bound. Only filters in
contact with a forced label contribute to the second factor. -/
def capacity (a : ι → Finset ι) (w : ι → ℝ) (b : ℝ) (P D : Finset ι) :=
  (∏ j ∈ P, w j)*(1+16*b)^(active a P D).card

namespace Weak

variable (h : Weak U a w b)
include h

omit [DecidableEq ι] in
theorem base : 1 ≤ 1+16*b := by linarith only [h.nonneg]

theorem positive (P D : Finset ι) : 0 ≤ capacity a w b P D :=
  mul_nonneg (prod_nonneg fun i _ => h.weight i) (pow_nonneg (zero_le_one.trans h.base) _)

theorem mono (P : Finset ι) (hs : E ⊆ D) :
    capacity a w b P E ≤ capacity a w b P D :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.base (card_le_card (active_mono hs)))
    (prod_nonneg fun i _ => h.weight i)

theorem single (hi : i ∈ U) (D : Finset ι) : capacity a w b {i} D ≤ 2*b := by
  rw [capacity,prod_singleton,mul_comm]
  exact mul_le_mul ((pow_le_pow_right₀ h.base
    (card_le_card (active_single a D i))).trans (h.overlap i hi))
    (h.step i hi) (h.weight _) (by norm_num)

theorem force (hi : i ∈ U) (hp : i ∉ P) (D : Finset ι) :
    capacity a w b (insert i P) D ≤ 2*b*capacity a w b P D := by
  have hh := pow_le_pow_right₀ h.base (active_insert a P D i)
  rw [pow_add] at hh
  have ht : (1+16*b)^(active a (insert i P) D).card ≤
      (1+16*b)^(active a P D).card * 2 :=
    hh.trans (mul_le_mul_of_nonneg_left (h.overlap i hi)
      (pow_nonneg (zero_le_one.trans h.base) _))
  rw [capacity,prod_insert hp,capacity]
  have hP := prod_nonneg (s:=P) (f:=w) (fun j _ => h.weight j)
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (h.step i hi) hP) ht
    (pow_nonneg (zero_le_one.trans h.base) _) (mul_nonneg h.nonneg hP)).trans_eq (by ring)

end Weak

theorem capacity_restore (w : ι → ℝ) (b : ℝ) (hi : i ∈ active a P D) :
    capacity a w b P D = capacity a w b P (D.erase i) * (1+16*b) := by
  rw [capacity,capacity,← active_size hi,pow_succ,mul_assoc]

end Qatlib.Papers.QImagTime19.MainResults.FilterDeletion
