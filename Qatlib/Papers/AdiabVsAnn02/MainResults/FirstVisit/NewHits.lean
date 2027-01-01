/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.ColdLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Strictly later first visits from an approximately cold law

On the root-on branch, every nonoptimal string has an extra factor of
the bath rate. This factor cancels against the off-branch mass, giving
a uniform bound including arbitrarily deep quenches.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

private theorem root_on (r : List (Trial n)) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2)
    (z : Bits n) :
    weight x (true,z) * extra [] r (true,z) ≤ 2*x * (1/2:ℝ)^(n-hammingWeight z) := by
  by_cases e : hammingWeight z = n
  · have h : goal (true,z) := ⟨rfl,e⟩
    have he : hit (step energy proposal) goal r (true,z) = 1 := by
      cases r <;> rw [hit,ite_eq_left h]
    rw [extra,List.nil_append,he,hit,ite_eq_left h,sub_self,mul_zero]
    positivity
  have h := weight_le z
  simp only [weight,ite_true]
  refine (mul_le_of_le_one_right (by positivity) (extra_bounds r (true,z)).2).trans ?_
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-hammingWeight z ≠ 0)
  rw [hk,pow_succ,pow_succ]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hu k) hx).trans_eq ?_
  ring

private theorem root_off (r : List (Trial n)) {x : ℝ} (hx : 0 ≤ x)
    (hr : ∀ c ∈ r, c.bath.rate ≤ 1/2) :
    (∑ z : Bits n, weight x (false,z) * extra [] r (false,z)) ≤
      (2:ℝ)^n * x * (r.length * risk n) := by
  have ha : (∑ z : Bits n, weight x (false,z) * extra [] r (false,z)) =
      (2:ℝ)^n * x * avg (fair n) (success r false) := by
    have he (z : Bits n) : extra [] r (false,z) = success r false z := by
      simp [extra,hit,goal,success]
    simp only [weight,Bool.false_eq_true,ite_false,he,avg,fair_mass,← mul_sum]
    rw [← mul_assoc,mul_right_comm ((2:ℝ)^n) x,← mul_pow]
    norm_num
  rw [ha]
  exact mul_le_mul_of_nonneg_left (from_off r hr) (by positivity)

private theorem leaf_mass (n : ℕ) :
    (∑ z : Bits n, (1/2:ℝ)^(n-hammingWeight z)) = (3/2:ℝ)^n := by
  have h := partition n (1/2)
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
  simp only [weight,ite_true,Bool.false_eq_true,ite_false,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [add_comm,add_left_cancel_iff] at h
  rwa [show (1:ℝ)+1/2 = 3/2 by norm_num] at h

/-- The probability of a strictly later visit under any cold
equilibrium law, uniformly down to zero temperature. -/
theorem cold_gibbs (r : List (Trial n)) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2)
    (hr : ∀ c ∈ r, c.bath.rate ≤ 1/2) :
    value (gibbs x) (extra [] r) ≤ r.length * risk n + 2 * (3/4:ℝ)^n := by
  have ha := sum_le_sum (s := univ) (fun z _ => root_on r hx hu z)
  rw [← mul_sum,leaf_mass] at ha
  have hb := root_off r hx hr
  unfold value gibbs
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [div_le_iff₀ (partition_pos hx n),partition,Fintype.sum_prod_type,Fintype.sum_bool]
  refine (add_le_add ha hb).trans ?_
  have he : 0 ≤ risk n := by unfold risk; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity : 0 ≤ (1+x)^n)) (by positivity))
  have hw : (3/2:ℝ)^n = (3/4:ℝ)^n * 2^n := by rw [← mul_pow]; norm_num
  rw [hw]
  exact le_of_eq (by ring)

/-- One checkpoint error suffices for all later visits. Temperature
one is allowed, and the schedule need never take this exact value. -/
theorem cold (r : List (Trial n)) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2)
    (hr : ∀ c ∈ r, c.bath.rate ≤ 1/2) {p : State n → ℝ} (hp : ∑ z, p z = 1) :
    value p (extra [] r) ≤ (3*r.length+2:ℝ) * (9/10:ℝ)^n + error x p := by
  refine (perturb_value hx hp (extra_bounds r)).trans (add_le_add ?_ le_rfl)
  refine (cold_gibbs r hx hu hr).trans ?_
  have ha : (337/384:ℝ)^n ≤ (9/10:ℝ)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hb : (3/4:ℝ)^n ≤ (9/10:ℝ)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  unfold risk
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) r.length)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
