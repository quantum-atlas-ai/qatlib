/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.SourceMainResults
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# Query accounting for randomized advice search

For Algorithm 3 of [Montanaro2011], each round first tests one sample from the advice.
After a miss it chooses an iteration count uniformly, amplifies a fresh preparation,
and verifies the measured candidate. A round's cost can correlate with its own outcome.
The expectation sums costs weighted by the probability of reaching their round, which
only depends on earlier rounds. The final exact search is charged its integer query
count. See [the preprint](https://arxiv.org/abs/0908.3066v1).
-/

noncomputable section

open scoped BigOperators
open Finset
open Qatlib.Papers.QSearchAdvice09.MainResults

namespace Qatlib.Papers.QSearchAdvice09.MainResults.AdviceSchedule

/-- The uniform mean of the Born probabilities after the possible iteration counts. -/
def amplifiedHit (p : ℝ) (m : ℕ) : ℝ :=
  (∑ r ∈ range m, Real.sin ((2 * (r : ℝ) + 1) * Real.arcsin (Real.sqrt p)) ^ 2) / m

/-- The uniform mean is the trigonometric expression of [Montanaro2011], Lemma A.1. -/
theorem amplifiedHit_eq (p : ℝ) (hp : 0 < p) (hp' : p < 1) (m : ℕ) (hm : 0 < m) :
    amplifiedHit p m = ampAvgSuccessProb p m := by
  let θ := Real.arcsin (Real.sqrt p)
  have hs : Real.sin θ = Real.sqrt p :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr hp'.le)
  have hc : Real.cos θ = Real.sqrt (1 - p) := by
    dsimp [θ]
    rw [Real.cos_arcsin, Real.sq_sqrt hp.le]
  have hprod : Real.sin θ * Real.cos θ = Real.sqrt (p * (1 - p)) := by
    rw [hs, hc, Real.sqrt_mul hp.le]
  have hne : Real.sin θ * Real.cos θ ≠ 0 := by
    rw [hprod]
    exact (Real.sqrt_pos.mpr (mul_pos hp (sub_pos.mpr hp'))).ne'
  unfold amplifiedHit ampAvgSuccessProb
  rw [div_eq_inv_mul, ← one_div, average_amp_success θ m hm hne, mul_assoc (8 * (m : ℝ)), hprod]

open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-- The uniform amplification trial has the stated success probability when its branches run
the prepared unitary circuit. -/
theorem uniform_circuit_hit {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (j : I) (S : Finset I) {p : ℝ} (m : ℕ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (hp : 0 < p) (hp' : p < 1)
    (hP : MeasureProb (preparedAAState A j) S = p) :
    (∑ r ∈ range m, MeasureProb (Run (preparedMark S) (preparedAACircuit A j r) (Ket j)) S) /
      m = amplifiedHit p m := by
  unfold amplifiedHit
  congr 1
  exact sum_congr rfl fun r _ => lemma_3_1 A j S p r hA hp hp' hP

/-- Averaging the squared sines gives a legitimate success probability. -/
theorem amplifiedHit_mem (p : ℝ) (m : ℕ) : 0 ≤ amplifiedHit p m ∧ amplifiedHit p m ≤ 1 := by
  refine ⟨by unfold amplifiedHit; positivity, ?_⟩
  by_cases hm : m = 0
  · simp [amplifiedHit, hm]
  unfold amplifiedHit
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm)).mpr
  calc
    _ ≤ ∑ _r ∈ range m, (1 : ℝ) :=
      sum_le_sum fun r _ => by
        nlinarith [Real.sin_sq_add_cos_sq ((2 * (r : ℝ) + 1) * Real.arcsin (Real.sqrt p))]
    _ = _ := by simp

/-- A uniform amplification trial charges one verification query in addition to its iteration count. -/
def verifiedTrialCost (m : ℕ) : ℝ := (∑ r ∈ range m, ((r : ℝ) + 1)) / m

/-- The mean cost of a verified uniform trial with a nonempty schedule is `(m + 1) / 2`. -/
theorem verifiedTrialCost_eq (m : ℕ) (hm : 0 < m) :
    verifiedTrialCost m = ((m : ℝ) + 1) / 2 := by
  have hs (n : ℕ) : (∑ r ∈ range n, ((r : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  unfold verifiedTrialCost
  rw [hs]
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

/-- The probability of reaching round `j` for independent fresh trials with the given miss rates. -/
def reach (miss : ℕ → ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, miss i

/-- The expected cost of the schedule, with fallback charged only when all rounds miss. -/
def expectedCost (miss roundCost : ℕ → ℝ) (rounds : ℕ) (fallback : ℝ) : ℝ :=
  (∑ j ∈ range rounds, reach miss j * roundCost j) + reach miss rounds * fallback

/-- The actual round cost charges one advice-sample verification, plus the verified uniform trial
only if that sample misses. The complementary event of stopping is built into the miss product. -/
def adviceExpectedQueries (k p : ℝ) (n fallback : ℕ) : ℝ :=
  expectedCost
    (fun j => (1 - p) * (1 - amplifiedHit p ⌊k ^ j⌋₊))
    (fun j => 1 + (1 - p) * verifiedTrialCost ⌊k ^ j⌋₊)
    (⌊Real.logb k (Real.sqrt (n : ℝ))⌋₊ + 1) fallback

/-- The two formulas for charging round costs agree by collecting each round's charge over the
event of reaching it. This identity does not require independence of the cost and outcome within
the round. -/
theorem reach_sum_eq_first_success (miss cost : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ range M, reach miss j * cost j) =
      (∑ j ∈ range M, reach miss j * (1 - miss j) * (∑ i ∈ range (j + 1), cost i)) +
        reach miss M * (∑ i ∈ range M, cost i) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ (f := fun j => reach miss j * cost j),
      sum_range_succ (f := fun j =>
        reach miss j * (1 - miss j) * (∑ i ∈ range (j + 1), cost i)),
      ih, show reach miss (M + 1) = reach miss M * miss M from prod_range_succ _ _,
      sum_range_succ (f := cost)]
    ring

/-- Ignoring advice-sample hits only increases the expected query budget. A rounded fallback costs
at most one extra query over its real-valued bound. For Algorithm 3 with growth factor `1.162`,
this gives the displayed upper bound for evaluations of the marking oracle. -/
theorem advice_expected_queries_le (n : ℕ) (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (fallback : ℕ) (hf : (fallback : ℝ) ≤ Real.pi / 4 * Real.sqrt (n : ℝ) + 1) :
    adviceExpectedQueries 1.162 p n fallback ≤
      min (83 / Real.sqrt p + 4 / 3) (53 * Real.sqrt (n : ℝ)) + 1 := by
  let k : ℝ := 1.162
  let M := ⌊Real.logb k (Real.sqrt (n : ℝ))⌋₊ + 1
  let miss := fun j : ℕ => 1 - ampAvgSuccessProb p ⌊k ^ j⌋₊
  let cost := fun j : ℕ => ((⌊k ^ j⌋₊ : ℕ) + (3 : ℝ)) / 2
  let b := Real.pi / 4 * Real.sqrt (n : ℝ)
  have hm (j : ℕ) : 0 < ⌊k ^ j⌋₊ := Nat.floor_pos.mpr (one_le_pow₀ (by norm_num [k]))
  have hit (j : ℕ) := amplifiedHit_eq p hp hp' _ (hm j)
  have hmiss (j : ℕ) : 0 ≤ miss j ∧ miss j ≤ 1 := by
    dsimp [miss]
    rw [← hit j]
    have h := amplifiedHit_mem p ⌊k ^ j⌋₊
    constructor <;> linarith [h.1, h.2]
  have hreach j : reach (fun i => (1 - p) * (1 - amplifiedHit p ⌊k ^ i⌋₊)) j ≤ reach miss j := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact mul_nonneg (sub_nonneg.mpr hp'.le) (sub_nonneg.mpr (amplifiedHit_mem _ _).2)
    · intro i _
      rw [hit i]
      exact mul_le_of_le_one_left (hmiss i).1 (by linarith)
  have hreach_le_one : reach miss M ≤ 1 := by
    exact prod_le_one₀ (fun i _ => (hmiss i).1) (fun i _ => (hmiss i).2)
  let actualMiss := fun j : ℕ => (1 - p) * (1 - amplifiedHit p ⌊k ^ j⌋₊)
  let actualCost := fun j : ℕ => 1 + (1 - p) * verifiedTrialCost ⌊k ^ j⌋₊
  have nonnegReach j : 0 ≤ reach miss j := prod_nonneg fun i _ => (hmiss i).1
  have hcost j : actualCost j ≤ cost j := by
    dsimp [actualCost, cost]
    rw [verifiedTrialCost_eq _ (hm j)]
    have h := mul_le_of_le_one_left (show 0 ≤ ((⌊k ^ j⌋₊ : ℕ) + (1 : ℝ)) / 2 by positivity)
      (show 1 - p ≤ 1 by linarith)
    linarith
  have hone j : 0 ≤ actualCost j := by
    dsimp [actualCost]
    exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hp'.le) (by
      unfold verifiedTrialCost
      positivity))
  have hmain : adviceExpectedQueries k p n fallback ≤ expectedCost miss cost M b + 1 := by
    change (∑ j ∈ range M, reach actualMiss j * actualCost j) + reach actualMiss M * fallback ≤
      ((∑ j ∈ range M, reach miss j * cost j) + reach miss M * b) + 1
    have hsum : (∑ j ∈ range M, reach actualMiss j * actualCost j) ≤
        ∑ j ∈ range M, reach miss j * cost j :=
      sum_le_sum fun j _ => mul_le_mul (hreach j) (hcost j) (hone j) (nonnegReach j)
    have hfall : reach actualMiss M * (fallback : ℝ) ≤ reach miss M * b + 1 := by
      have hscale := mul_le_mul_of_nonneg_left (show (fallback : ℝ) ≤ b + 1 from hf)
        (nonnegReach M)
      have hreachFall := mul_le_mul_of_nonneg_right (hreach M) (Nat.cast_nonneg fallback)
      linarith only [hscale, hreachFall, hreach_le_one, mul_add (reach miss M) b 1,
        mul_one (reach miss M)]
    linarith
  have hproxy : expectedCost miss cost M b = alg3QueryModel k p n := by
    unfold expectedCost alg3QueryModel
    change (∑ j ∈ range M, reach miss j * cost j) + reach miss M * b =
      (∑ j ∈ range M, reach miss j * ampAvgSuccessProb p ⌊k ^ j⌋₊ *
        (∑ i ∈ range (j + 1), cost i)) +
        reach miss M * ((∑ i ∈ range M, cost i) + b)
    rw [reach_sum_eq_first_success]
    have heq (j : ℕ) : 1 - miss j = ampAvgSuccessProb p ⌊k ^ j⌋₊ := by dsimp [miss]; ring
    simp_rw [heq]
    ring
  rw [hproxy] at hmain
  exact hmain.trans (add_le_add_left (prop_3_2 n hn p hp hp') 1)

/-- Taking the ceiling of the exact Grover fallback budget gives the integer schedule bound. -/
theorem rounded_advice_expected_queries_le (n : ℕ) (hn : 0 < n) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) :
    adviceExpectedQueries 1.162 p n ⌈Real.pi / 4 * Real.sqrt (n : ℝ)⌉₊ ≤
      min (83 / Real.sqrt p + 4 / 3) (53 * Real.sqrt (n : ℝ)) + 1 :=
  advice_expected_queries_le n hn hp hp' _ (Nat.ceil_lt_add_one (by positivity)).le

end Qatlib.Papers.QSearchAdvice09.MainResults.AdviceSchedule
