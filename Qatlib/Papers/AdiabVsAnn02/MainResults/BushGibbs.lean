/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushTail
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Escape after an equilibrium checkpoint

On p. 12 of arXiv:quant-ph/0201031v1 the root is overwhelmingly likely
to be off by the time the process has followed equilibrium to temperature
one. We compute the exact two branch weights and bound the probability
of ever reaching the optimum during the remainder of a cooling run.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Bush

open Finset Filter
open scoped Topology
variable {n : ℕ}

/-- Boltzmann weight of the actual bit configuration, with x the
unit-uphill acceptance probability. -/
def weight (x : ℝ) (z : State n) : ℝ :=
  if z.1 then x^(n-hammingWeight z.2) else x

/-- The expression agrees with the Gibbs rule for the original cost. -/
theorem weight_eq (β : ℝ) (z : State n) :
    weight (Real.exp (-β)) z = Real.exp (-β * energy z) := by
  rcases z with ⟨b,z⟩
  cases b
  · simp [weight,energy,bushCost]
  · simp only [weight,ite_true,energy,bushCost_true]
    rw [← Real.exp_nat_mul,Nat.cast_sub (weight_le z),mul_comm]

private theorem leaf_partition (n : ℕ) (x : ℝ) :
    (∑ z : Bits n, x^(n-hammingWeight z)) = (1+x)^n := by
  let f (_ : Fin n) (b : Bool) := x ^ bitToNat (!b)
  have he (z : Bits n) : ∑ i, bitToNat (!z i) = n-hammingWeight z := by
    have h : (∑ i, bitToNat (!z i)) + hammingWeight z = n := by
      unfold hammingWeight
      rw [← sum_add_distrib]
      have ha (i) : bitToNat (!z i) + bitToNat (z i) = 1 := by
        cases z i <;> simp [bitToNat]
      simp [ha]
    omega
  have hw (z : Bits n) : x^(n-hammingWeight z) = ∏ i, f i (z i) := by
    unfold f
    rw [prod_pow_eq_pow_sum,he]
  simp only [hw]
  rw [← Fintype.prod_sum f]
  simp [f,bitToNat,add_comm]

/-- The root-off and root-on branches carry weights x 2^n and (1+x)^n.
The one-unit correction to the energy has been retained. -/
theorem partition (n : ℕ) (x : ℝ) :
    ∑ z : State n, weight x z = (2:ℝ)^n * x + (1+x)^n := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [weight,ite_true,Bool.false_eq_true,ite_false,leaf_partition,sum_const,
    card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  ring

/-- Probability of a first visit starting from the full equilibrium law. -/
def equilibrium (x : ℝ) (l : List (Trial n)) :=
  (∑ z : State n, weight x z * success l z.1 z.2) / ∑ z : State n, weight x z

private theorem off_sum (l : List (Trial n)) (x : ℝ) :
    (∑ z, x * success l false z) = (2:ℝ)^n * x * avg (fair n) (success l false) := by
  simp only [avg,fair_mass,← mul_sum]
  rw [← mul_assoc,mul_right_comm ((2:ℝ)^n) x,← mul_pow]
  norm_num

/-- Starting in Gibbs equilibrium, the chance of success is bounded by
the initial root-on weight plus the chance of leaving the root-off branch. -/
theorem equilibrium_bound {x : ℝ} (hx : 0 < x) (l : List (Trial n))
    (hl : ∀ c ∈ l, c.bath.rate ≤ 1/2) :
    equilibrium x l ≤ l.length * risk n + ((1+x)/2)^n / x := by
  have h₁ : (∑ z : Bits n, x^(n-hammingWeight z) * success l true z) ≤ (1+x)^n :=
    (sum_le_sum fun z _ => mul_le_of_le_one_right (by positivity :
      0 ≤ x^(n-hammingWeight z)) (success_bounds l true z).2).trans_eq (leaf_partition n x)
  have h₂ : (∑ z, x * success l false z) ≤ 2^n * x * (l.length * risk n) := by
    rw [off_sum]
    exact mul_le_mul_of_nonneg_left (from_off l hl) (by positivity)
  have hr : 0 ≤ risk n := by unfold risk; positivity
  unfold equilibrium
  rw [partition,div_le_iff₀ (by positivity),Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [weight,ite_true,Bool.false_eq_true,ite_false]
  refine (add_le_add h₁ h₂).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity : 0 ≤ (1+x)^n)) (by positivity))
  rw [div_pow]
  exact le_of_eq (by field_simp; ring)

/-- At temperature one the root-on branch is exponentially unlikely.
All subsequent baths may be chosen arbitrarily at or below this temperature. -/
theorem at_one (l : List (Trial n)) (hl : ∀ c ∈ l, c.bath.rate ≤ Real.exp (-1)) :
    equilibrium (Real.exp (-1)) l ≤ l.length * risk n + Real.exp 1 * (3/4:ℝ)^n := by
  have h : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div,one_div_le_one_div (by positivity) (by norm_num)]
    linarith [Real.add_one_le_exp 1]
  refine (equilibrium_bound (Real.exp_pos _) l (fun c hc => (hl c hc).trans h)).trans ?_
  apply add_le_add le_rfl
  rw [div_eq_mul_inv,← Real.exp_neg,neg_neg,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : (1+Real.exp (-1))/2 ≤ 3/4) n) (Real.exp_pos _).le

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Bush
