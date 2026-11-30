/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TriangleFind16.MainResults.AppendixB

/-!
# Second moment for a uniformly chosen subset

[CaretteLauriereMagniez2016Triangle], Lemma B.3
([arXiv:1609.07786v2](https://arxiv.org/html/1609.07786v2#A2)).
For a fixed-size sample, two distinct inclusion indicators have joint
probability `x (x-1) / (n (n-1))`. This probability is bounded by the
product of the marginal probabilities, which gives the source inequality.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.TriangleFind16.MainResults

open Qatlib.Papers.TriangleFind16.MainResults

/-- Dividing the one-element inclusion count by the total gives the sampling fraction. -/
private theorem choose_inclusion_ratio (n x : ℕ) (hx : 1 ≤ x) (hxn : x ≤ n) :
    ((n - 1).choose (x - 1) : ℝ) / (n.choose x : ℝ) = (x : ℝ) / (n : ℝ) := by
  have hc : (0 : ℝ) < (n.choose x : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hxn)
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  apply (div_eq_div_iff hc.ne' hn.ne').mpr
  have h := Nat.add_one_mul_choose_eq (n - 1) (x - 1)
  rw [Nat.sub_add_cancel (hx.trans hxn), Nat.sub_add_cancel hx] at h
  have hcast : (n : ℝ) * ((n - 1).choose (x - 1) : ℝ) =
      (n.choose x : ℝ) * (x : ℝ) := by exact_mod_cast h
  nlinarith only [hcast]

/-- The exact joint inclusion probability is at most the product of the marginal probabilities. -/
theorem choose_pair_ratio_le (n x : ℕ) (hx : 2 ≤ x) (hxn : x ≤ n) :
    ((n - 2).choose (x - 2) : ℝ) / (n.choose x : ℝ) ≤ ((x : ℝ) / (n : ℝ)) ^ 2 := by
  have h₁ := choose_inclusion_ratio n x (by omega) hxn
  have h₂ := choose_inclusion_ratio (n - 1) (x - 1) (by omega) (by omega)
  have hm : (0 : ℝ) < ((n - 1).choose (x - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc : (0 : ℝ) < (n.choose x : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hxn)
  have hv : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv' : (0 : ℝ) < ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  rw [show n - 1 - 1 = n - 2 by omega, show x - 1 - 1 = x - 2 by omega,
    Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h₂
  have hfrac : ((x : ℝ) - 1) / ((n : ℝ) - 1) ≤ (x : ℝ) / (n : ℝ) := by
    apply (div_le_div_iff₀ hv' hv).mpr
    have hxR : (x : ℝ) ≤ n := Nat.cast_le.mpr hxn
    nlinarith only [hxR]
  calc
    _ = (((n - 2).choose (x - 2) : ℝ) / ((n - 1).choose (x - 1) : ℝ)) *
          (((n - 1).choose (x - 1) : ℝ) / (n.choose x : ℝ)) := by
      field_simp [hm.ne', hc.ne']
    _ = (((x : ℝ) - 1) / ((n : ℝ) - 1)) * ((x : ℝ) / (n : ℝ)) := by rw [h₂, h₁]
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hfrac (div_nonneg (Nat.cast_nonneg _) hv.le)

/-- The without-replacement second moment is bounded by the mean plus its square. -/
theorem subset_second_moment_le {α : Type} [DecidableEq α]
    (N V : Finset α) (hN : N ⊆ V) {x : ℕ} (hx : 1 ≤ x) (hxV : x ≤ V.card) :
    (𝔼 S ∈ V.powersetCard x, ((N ∩ S).card : ℝ) ^ 2) ≤
      (x : ℝ) * N.card / V.card + ((x : ℝ) * N.card / V.card) ^ 2 := by
  by_cases hx2 : 2 ≤ x
  · rw [Finset.expect_eq_sum_div_card, sum_sq_card_inter N V hN hx2, Finset.card_powersetCard,
      add_div, mul_div_assoc, mul_div_assoc, choose_inclusion_ratio V.card x hx hxV]
    have hcard : (N.card : ℝ) * ((N.card : ℝ) - 1) ≤ (N.card : ℝ) ^ 2 := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) N.card]
    have hpair := choose_pair_ratio_le V.card x hx2 hxV
    calc
      _ ≤ (N.card : ℝ) * ((x : ℝ) / V.card) +
          (N.card : ℝ) ^ 2 * ((x : ℝ) / V.card) ^ 2 :=
        add_le_add le_rfl (mul_le_mul hcard hpair (by positivity) (sq_nonneg _))
      _ = _ := by ring
  · have hpoint (S : Finset α) (hS : S ∈ V.powersetCard x) :
        ((N ∩ S).card : ℝ) ^ 2 = ((N ∩ S).card : ℝ) := by
      have hz := (Finset.card_le_card (Finset.inter_subset_right : N ∩ S ⊆ S))
      rw [(Finset.mem_powersetCard.mp hS).2] at hz
      have hc : (N ∩ S).card = 0 ∨ (N ∩ S).card = 1 := by omega
      rcases hc with hc | hc <;> simp [hc]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_congr rfl hpoint,
      ← Finset.expect_eq_sum_div_card, expect_card_inter N V hN hx hxV]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Lemma B.3 when the expected intersection size is at least one. -/
theorem subset_second_moment_le_twice_square {α : Type} [DecidableEq α]
    (N V : Finset α) (hN : N ⊆ V) {x : ℕ} (hx : 1 ≤ x) (hxV : x ≤ V.card)
    (hmean : V.card ≤ x * N.card) :
    (𝔼 S ∈ V.powersetCard x, ((N ∩ S).card : ℝ) ^ 2) ≤
      2 * ((x : ℝ) * N.card / V.card) ^ 2 := by
  have hv : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 1 ≤ (x : ℝ) * N.card / V.card := by
    apply (le_div_iff₀ hv).mpr
    simpa using (show (V.card : ℝ) ≤ (x : ℝ) * N.card by exact_mod_cast hmean)
  refine (subset_second_moment_le N V hN hx hxV).trans ?_
  have h := mul_le_mul_of_nonneg_right hm (le_trans zero_le_one hm)
  nlinarith only [h]

end Qatlib.Papers.TriangleFind16.MainResults
