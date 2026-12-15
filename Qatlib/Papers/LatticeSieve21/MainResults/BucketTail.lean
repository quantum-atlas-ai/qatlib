/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bucket concentration for random spherical filters

[ChaillouxLoyer2021LatticeSieve], Proposition 6
([arXiv:2105.05608v1](https://arxiv.org/html/2105.05608v1)).
The proof counts cap hits in an independent sample from a finite law.
Each event may be given by a spherical cap on that law's support. The
probability of a single hit enters as its finite event mass.
-/

@[expose] public section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators Classical

namespace Qatlib.Papers.LatticeSieve21.MainResults

variable {X : Type*} [Fintype X]

/-- The number of sampled points in the cap, as a real-valued random variable. -/
noncomputable def bucketCount {n : ℕ} (cap : X → Prop) [DecidablePred cap]
    (ω : Fin n → X) : ℝ :=
  ∑ i, if cap (ω i) then 1 else 0

/-- A single cap indicator has exponential moment `1 + p (exp t - 1)`. -/
theorem hit_exponential_moment (law : FinDist X) (cap : X → Prop) [DecidablePred cap] (t : ℝ) :
    law.expect (fun x => Real.exp (t * (if cap x then 1 else 0))) =
      1 + (Real.exp t - 1) * eventMass law cap := by
  rw [FinDist.expect]
  calc
    _ = ∑ x, (law.prob x + (if cap x then (Real.exp t - 1) * law.prob x else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : cap x
      · simp [hx]
        ring
      · simp [hx]
    _ = _ := by
      rw [Finset.sum_add_distrib, law.sum_one, ← Finset.sum_filter, ← Finset.mul_sum, eventMass]

/-- Independent sampling makes the bucket's exponential moment the power of the
single-hit moment. -/
theorem bucket_exponential_moment [DecidableEq X] (law : FinDist X) (cap : X → Prop)
    [DecidablePred cap] (n : ℕ) (t : ℝ) :
    (independent (fun _ : Fin n => law)).expect (fun ω => Real.exp (t * bucketCount cap ω)) =
      (1 + (Real.exp t - 1) * eventMass law cap) ^ n := by
  calc
    _ = (independent (fun _ : Fin n => law)).expect
          (fun ω => ∏ i, Real.exp (t * (if cap (ω i) then 1 else 0))) := by
      congr 1
      funext ω
      rw [bucketCount, Finset.mul_sum, Real.exp_sum]
    _ = _ := by
      rw [independent_expect_product (fun _ : Fin n => law)
        (fun _ x => Real.exp (t * (if cap x then 1 else 0)))]
      simp only [hit_exponential_moment, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Proposition 6 for a finite product law. For `n` draws of cap mass `p`,
the probability of reaching twice `n p` is at most `exp(-n p / 3)`. -/
theorem bucket_twice_mean_tail [DecidableEq X] (law : FinDist X) (cap : X → Prop)
    [DecidablePred cap] (n : ℕ) :
    eventMass (independent (fun _ : Fin n => law))
        (fun ω => 2 * ((n : ℝ) * eventMass law cap) ≤ bucketCount cap ω) ≤
      Real.exp (-((n : ℝ) * eventMass law cap) / 3) := by
  let p := eventMass law cap
  let m := (n : ℝ) * p
  have hp : 0 ≤ p := eventMass_nonneg law cap
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) hp
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : 2 / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hmgf : (independent (fun _ : Fin n => law)).expect
      (fun ω => Real.exp (Real.log 2 * bucketCount cap ω)) ≤ Real.exp m := by
    rw [bucket_exponential_moment, hexp]
    change (1 + (2 - 1) * p) ^ n ≤ Real.exp ((n : ℝ) * p)
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (add_nonneg zero_le_one hp)
    simpa only [add_comm] using Real.add_one_le_exp p
  calc
    _ ≤ Real.exp (-(Real.log 2 * (2 * m))) *
          (independent (fun _ : Fin n => law)).expect
            (fun ω => Real.exp (Real.log 2 * bucketCount cap ω)) :=
      chernoff_upper (independent (fun _ : Fin n => law)) (bucketCount cap) (2 * m) (Real.log 2) ht
    _ ≤ Real.exp (-(Real.log 2 * (2 * m))) * Real.exp m :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ ≤ Real.exp (-m / 3) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hd := mul_le_mul_of_nonneg_right hlog hm
      linarith

end Qatlib.Papers.LatticeSieve21.MainResults
