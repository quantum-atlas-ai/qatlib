/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeCold
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Vanishing polynomial-time success for the spike

Section 5 of arXiv:quant-ph/0201031v1. A run may cool abruptly or
gradually, and the order of the proposed bits is arbitrary. Before
the first visit to the weight m+1 layer we compare to the exact
product law of the process without a spike. The remaining cold
proposals are handled by their first crossing probabilities.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Spike

open Finset Filter
open scoped Classical Topology
variable {m : ℕ}

private theorem one_hot (c : Choice (Fin (4*m))) (l : List (Choice (Fin (4*m))))
    (z : Bits (4*m)) :
    hit (step energy flip) goal (c::l) z ≤
      test m z + step linear flip c (hit (step energy flip) goal l) z := by
  rcases le_or_gt (hammingWeight z) (m+1) with h|h
  · have hs := (hit_bounds (step_bounded energy flip) goal (c::l) z).2
    have hu := (step_bounded linear flip c _ (hit_bounds (step_bounded energy flip) goal l) z).1
    exact hs.trans (le_add_of_le_of_nonneg (test_covers h) hu)
  have hg : ¬goal z := by unfold goal; omega
  have hf := flip_weight c.site z
  have hy : m < hammingWeight (flip c.site z) := by
    cases e : z c.site <;> simp [e,bitToNat] at hf <;> omega
  have he : energy z = linear z := spikeCost_off _ _ (by omega)
  have he' : energy (flip c.site z) = linear (flip c.site z) := spikeCost_off _ _ (by omega)
  rw [hit,ite_eq_right hg]
  unfold step propose
  rw [he,he']
  exact le_add_of_nonneg_left (test_nonneg _)

private theorem all_cold (hm : 0 < m) (l : List (Choice (Fin (4*m))))
    (hl : ∀ c ∈ l, c.bath.rate ≤ 3/4) {p : Fin (4*m) → ℝ} (hp : Warm p l) :
    avg p (hit (step energy flip) goal l) ≤ 2 * decay^m + l.length * cliff m := by
  have hu (z : Bits (4*m)) : hit (step energy flip) goal l z ≤
      test m z + l.length * cliff m := by
    rcases le_or_gt (hammingWeight z) m with h|h
    · exact (hit_bounds (step_bounded energy flip) goal l z).2.trans
        (le_add_of_le_of_nonneg (test_covers (by omega : hammingWeight z ≤ m+1))
          (by unfold cliff; positivity))
    · exact le_add_of_nonneg_of_le (test_nonneg z) (cold hm l hl z h)
  refine (avg_mono hp.valid hu).trans ?_
  rw [avg_add]
  exact add_le_add (warm_tail hp) le_rfl

private theorem starting_law (hm : 0 < m) (l : List (Choice (Fin (4*m))))
    (hc : Cooling l) (p : Fin (4*m) → ℝ) (hp : Warm p l) :
    avg p (hit (step energy flip) goal l) ≤
      (l.length+1:ℝ) * (2 * decay^m) + l.length * cliff m := by
  have hd : 0 ≤ decay^m := pow_nonneg (by norm_num [decay]) _
  induction l generalizing p with
  | nil =>
    simpa using all_cold hm [] (by simp) hp
  | cons c l ih =>
    have hpair := List.pairwise_cons.mp hc
    rcases le_or_gt c.bath.rate (3/4) with hx|hx
    · have hl : ∀ d ∈ c::l, d.bath.rate ≤ 3/4 := by
        intro d h
        rcases List.mem_cons.mp h with rfl|h
        · exact hx
        · exact (show d.bath.rate ≤ c.bath.rate from hpair.1 _ h).trans hx
      refine (all_cold hm _ hl hp).trans (add_le_add ?_ le_rfl)
      exact le_mul_of_one_le_left (by positivity) (by simp; positivity)
    have hf := avg_mono hp.valid (one_hot c l)
    have hs (f g : Bits (4*m) → ℝ) : avg p (fun z => f z + g z) = avg p f + avg p g :=
      by simp only [avg,mul_add,sum_add_distrib]
    rw [hs,update_avg] at hf
    have hu := ih hpair.2 _ (warm_next hp hc hx.le)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    refine hf.trans ((add_le_add (warm_tail hp) hu).trans ?_)
    have h₀ : 0 ≤ cliff m := by unfold cliff; positivity
    linarith

/-- First visit to the zero-energy layer in a deterministic cooling
schedule. The initial string is uniform, and updates include both
the infinite-temperature and frozen rules. -/
theorem hit_bound (hm : 0 < m) (l : List (Choice (Fin (4*m)))) (hc : Cooling l) :
    avg (fair (4*m)) (hit (step energy flip) goal l) ≤
      4 * (l.length+1:ℝ) * decay^m := by
  have he := starting_law hm l hc _ (fair_warm l)
  have hd : 0 ≤ decay^m := pow_nonneg (by norm_num [decay]) _
  linarith [mul_le_mul_of_nonneg_left (cliff_le hm) (Nat.cast_nonneg (α := ℝ) l.length)]

/-- The same upper bound holds if a schedule is drawn independently
from any finite distribution before initializing the bits. -/
theorem mixture {Ω : Type} [Fintype Ω] (hm : 0 < m) {T : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (l : Ω → List (Choice (Fin (4*m)))) (hc : ∀ ω, Cooling (l ω))
    (hl : ∀ ω, (l ω).length ≤ T) :
    (∑ ω, p ω * avg (fair (4*m)) (hit (step energy flip) goal (l ω))) ≤
      4 * ((T:ℝ)+1) * decay^m := by
  have hd : 0 ≤ decay^m := pow_nonneg (by norm_num [decay]) _
  have htot : (∑ ω, p ω * (4 * ((T:ℝ)+1) * decay^m)) = 4 * ((T:ℝ)+1) * decay^m := by
    rw [← sum_mul,ht,one_mul]
  refine le_trans ?_ htot.le
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((hit_bound hm _ (hc ω)).trans ?_) (hp ω)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.mpr (hl ω)) le_rfl) (by norm_num)) hd

/-- Any polynomial number of proposals has vanishing success probability. -/
theorem polynomial_failure (l : ∀ m, List (Choice (Fin (4*m)))) (a k : ℕ)
    (hc : ∀ m, Cooling (l m)) (hl : ∀ m, (l m).length ≤ a*m^k) :
    Tendsto (fun m => avg (fair (4*m)) (hit (step energy flip) goal (l m))) atTop (𝓝 0) := by
  have h₀ : 0 ≤ decay := by norm_num [decay]
  have h₁ : decay < 1 := by norm_num [decay]
  have he := tendsto_pow_const_mul_const_pow_of_lt_one k h₀ h₁
  have hd := tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁
  have hu := ((he.const_mul (a:ℝ)).add hd).const_mul (4:ℝ)
  rw [mul_zero,add_zero,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun m => sum_nonneg fun z _ =>
      mul_nonneg (law_nonneg (fair_bounds _) z)
        (hit_bounds (step_bounded energy flip) goal (l m) z).1
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have ht : ((l m).length:ℝ) ≤ a*(m:ℝ)^k := by exact_mod_cast hl m
    refine (hit_bound hm _ (hc m)).trans ?_
    calc
      _ ≤ 4 * ((a:ℝ)*m^k+1) * decay^m := by gcongr
      _ = _ := by ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Spike
