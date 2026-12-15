/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Concentration for counts in the independent center sample

Proposition 4.4 and Lemma 4.6 of [ApersEtAl22] count the centers
inside a fixed vertex set. The exponential moment factors on
that set even though all vertices are sampled in a common trial.
The real-valued count supports the original fractional thresholds.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators

namespace Qatlib.Papers.StarCut22.MainResults

/-- The two ordinary outcomes of a Bernoulli variable with parameter `p`. -/
def centerBit (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : FinDist Bool where
  prob b := if b then p else 1-p
  nonneg := by intro b; cases b <;> simp [hp₀, hp₁]
  sum_one := by rw [Fintype.sum_bool]; simp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The actual common law of the independent center choices for every vertex. -/
def centerSample (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : FinDist (V → Bool) :=
  independent fun _ : V => centerBit p hp₀ hp₁

/-- The number of selected centers that lie in a fixed set. -/
def sampledCount (U : Finset V) (ω : V → Bool) : ℝ :=
  ∑ v ∈ U, if ω v then 1 else 0

/-- The exponential moment for the number of selected centers in a
fixed subset depends only on its size and the sampling parameter. -/
theorem center_count_mgf (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (U : Finset V) (t : ℝ) :
    (centerSample p hp₀ hp₁).expect (fun ω => Real.exp (t * sampledCount U ω)) =
      (1 + p * (Real.exp t - 1)) ^ U.card := by
  let f (v : V) (b : Bool) := Real.exp (t * (if v ∈ U then (if b then 1 else 0) else 0))
  have hexp (ω : V → Bool) : Real.exp (t * sampledCount U ω) = ∏ v, f v (ω v) := by
    rw [← Real.exp_sum]
    congr 1
    unfold sampledCount
    rw [Finset.mul_sum]
    simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hmean (v : V) : (centerBit p hp₀ hp₁).expect (f v) =
      if v ∈ U then 1 + p * (Real.exp t - 1) else 1 := by
    unfold FinDist.expect
    rw [Fintype.sum_bool]
    by_cases hv : v ∈ U
    · simp [f, centerBit, hv]
      ring
    · simp [f, centerBit, hv]
  simp_rw [hexp]
  rw [centerSample, independent_expect_product]
  simp_rw [hmean]
  rw [← Finset.prod_filter]
  simp

private theorem center_mgf_bound (p t : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    (1 + p * (Real.exp t - 1))^n ≤ Real.exp ((n : ℝ) * p * (Real.exp t - 1)) := by
  rw [show (n : ℝ) * p * (Real.exp t - 1) = (n : ℝ) * (p * (Real.exp t - 1)) by ring,
    Real.exp_nat_mul]
  have hbase : 0 ≤ 1 + p * (Real.exp t - 1) := by
    calc
      _ = (1 - p) + p * Real.exp t := by ring
      _ ≥ 0 := add_nonneg (sub_nonneg.mpr hp₁) (mul_nonneg hp₀ (Real.exp_nonneg _))
  exact pow_le_pow_left₀ hbase (by simpa only [add_comm] using Real.add_one_le_exp (p * (Real.exp t - 1))) _

/-- The exponential moment gives the usual Chernoff upper count
bound for any nonnegative exponential parameter. -/
theorem center_count_upper (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (U : Finset V) (a t : ℝ) (ht : 0 ≤ t) :
    eventMass (centerSample p hp₀ hp₁) (fun ω => a ≤ sampledCount U ω) ≤
      Real.exp ((U.card : ℝ) * p * (Real.exp t - 1) - t*a) := by
  have h := chernoff_upper (centerSample p hp₀ hp₁) (sampledCount U) a t ht
  rw [center_count_mgf] at h
  refine h.trans ?_
  rw [show (U.card : ℝ) * p * (Real.exp t - 1) - t*a =
    -(t*a) + (U.card : ℝ) * p * (Real.exp t - 1) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (center_mgf_bound p t hp₀ hp₁ U.card) (Real.exp_nonneg _)

/-- Apply the same moment to the negative count to bound a lower tail. -/
theorem center_count_lower (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (U : Finset V) (a t : ℝ) (ht : 0 ≤ t) :
    eventMass (centerSample p hp₀ hp₁) (fun ω => sampledCount U ω ≤ a) ≤
      Real.exp ((U.card : ℝ) * p * (Real.exp (-t) - 1) + t*a) := by
  have h := chernoff_upper (centerSample p hp₀ hp₁) (fun ω => -sampledCount U ω) (-a) t ht
  simp only [neg_le_neg_iff, mul_neg, neg_neg, ← neg_mul] at h
  rw [center_count_mgf] at h
  refine h.trans ?_
  rw [show (U.card : ℝ) * p * (Real.exp (-t) - 1) + t*a =
    t*a + (U.card : ℝ) * p * (Real.exp (-t) - 1) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (center_mgf_bound p (-t) hp₀ hp₁ U.card) (Real.exp_nonneg _)

/-- The size tail in part 1 of Proposition 4.4. -/
theorem center_count_doubles (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (U : Finset V) :
    eventMass (centerSample p hp₀ hp₁) (fun ω => 2 * p * U.card ≤ sampledCount U ω) ≤
      Real.exp (-(p * U.card) / 3) := by
  refine (center_count_upper p hp₀ hp₁ U _ (Real.log 2) (Real.log_nonneg (by norm_num))).trans ?_
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hlog : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [mul_le_mul_of_nonneg_left hlog (mul_nonneg hp₀ (Nat.cast_nonneg U.card))]

/-- The neighbor-count lower tail at ninety percent of its mean,
as in part 2 of Proposition 4.4. -/
theorem center_count_below_ninety (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (U : Finset V) :
    eventMass (centerSample p hp₀ hp₁) (fun ω => sampledCount U ω ≤ (9/10) * p * U.card) ≤
      Real.exp (-(p * U.card) / 200) := by
  refine (center_count_lower p hp₀ hp₁ U _ (1/10) (by norm_num)).trans ?_
  have hbd : Real.exp (-(1/10 : ℝ)) ≤ 181/200 := by
    have h := (abs_le.mp (Real.exp_bound (x := -(1/10 : ℝ)) (n := 5) (by norm_num) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h ⊢
    linarith
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hbd (mul_nonneg hp₀ (Nat.cast_nonneg U.card))]

end Qatlib.Papers.StarCut22.MainResults
