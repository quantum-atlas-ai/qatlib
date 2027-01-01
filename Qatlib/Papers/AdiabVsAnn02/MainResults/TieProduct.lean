/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison of two independent bit laws

The argument replaces one coordinate at a time, within a fixed
realized sequence of sites.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Finset
variable {n : ℕ} {f : Bits n → ℝ} {p q : Fin n → ℝ}

/-- Payoffs in the unit interval include indicators of all events. -/
def Payoff (f : Bits n → ℝ) := ∀ z, f z ∈ Set.Icc (0:ℝ) 1

private theorem split (p : Fin n → ℝ) (z : Bits n) (i : Fin n) :
    law p z = bern (p i) (z i) * ∏ j ∈ univ.erase i, bern (p j) (z j) :=
  (mul_prod_erase _ (fun j => bern (p j) (z j)) (mem_univ i)).symm

private theorem replace (p : Fin n → ℝ) (z : Bits n) (i : Fin n) (a : ℝ) :
    law (Function.update p i a) z = bern a (z i) * ∏ j ∈ univ.erase i, bern (p j) (z j) := by
  rw [split _ _ i,Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

private theorem single (hf : Payoff f) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (i : Fin n) (a : ℝ) :
    |avg p f - avg (Function.update p i a) f| ≤ 2*|p i-a| := by
  let r := Function.update p i (1/2)
  have hr (j) : r j ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : j=i
    · subst j; norm_num [r]
    · simpa [r,h] using hp j
  have he (z : Bits n) : |law p z-law (Function.update p i a) z| =
      2*|p i-a| * law r z := by
    have h : |bern (p i) (z i)-bern a (z i)| = |p i-a| := by
      cases z i <;> simp [bern,abs_sub_comm]
    rw [split _ _ i,replace,← sub_mul,abs_mul,h,show r = Function.update p i (1/2) from rfl,replace]
    have hn : 0 ≤ ∏ j ∈ univ.erase i, bern (p j) (z j) := by
      refine prod_nonneg fun j _ => ?_
      unfold bern
      split
      · exact (hp j).1
      · exact sub_nonneg.mpr (hp j).2
    rw [abs_of_nonneg hn,show bern (1/2) (z i) = 1/2 by unfold bern; split <;> norm_num]
    ring
  unfold avg
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z, 2*|p i-a| * law r z := by
      apply sum_le_sum
      intro z _
      rw [← sub_mul,abs_mul,he,abs_of_nonneg (hf z).1]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (law_nonneg hr z)) (hf z).2
    _ = _ := by rw [← mul_sum,law_total,mul_one]

private theorem changed (hf : Payoff f) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (s : Finset (Fin n)) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, i ∉ s → p i = q i) :
    |avg p f-avg q f| ≤ 2 * ∑ i ∈ s, |p i-q i| := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have e : p=q := funext fun i => hs i (by simp)
    simp [e]
  | @insert i s hi ih =>
    let r := Function.update p i (q i)
    have hr (j) : r j ∈ Set.Icc (0:ℝ) 1 := by
      by_cases h : j=i
      · subst j; simpa [r] using hq i
      · simpa [r,h] using hp j
    have hh (j) (hj : j ∉ s) : r j = q j := by
      by_cases h : j=i
      · subst j; simp [r]
      · rw [show r = Function.update p i (q i) from rfl,Function.update_of_ne h]
        exact hs j (by simp [h,hj])
    have e : ∑ j ∈ s, |r j-q j| = ∑ j ∈ s, |p j-q j| := by
      refine sum_congr rfl fun j hj => ?_
      have h : j ≠ i := by rintro rfl; contradiction
      simp [r,h]
    have h := ih hr hh
    rw [e] at h
    rw [sum_insert hi,mul_add]
    exact (abs_sub_le _ (avg r f) _).trans (add_le_add (single hf hp i (q i)) h)

/-- Comparing two product laws costs at most twice the sum of
coordinate discrepancies for every bounded test. -/
theorem product_error (hf : Payoff f) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) :
    |avg p f-avg q f| ≤ 2 * ∑ i, |p i-q i| :=
  changed hf hq _ hp (by simp)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
