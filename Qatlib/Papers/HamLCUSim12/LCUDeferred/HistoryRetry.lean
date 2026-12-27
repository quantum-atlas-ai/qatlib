/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.LCUDeferred.SubtractionRetryTailHami
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator

@[expose] public section

/-!
# Counting retries with history-dependent failure probabilities

The counting argument of [ChildsWiebe2012], Lemma 11, uses at most 3r attempted
subtractions and one inversion per failed subtraction. Model the outcomes on a
finite probability space, counting an unattempted trial as a false flag. At
every history the mass that fails on the next trial must be at most half of
the mass of that history. This formulation includes histories of mass zero.

No independence is required. For a law conditioned on a future event, the
history inequalities must hold under that conditional law. This result neither
assumes nor establishes the accuracy of a successful simulation.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, p. 12.
-/

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Papers.HamLCUSim12.LCUDeferred

variable {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (fail : ℕ → Ω → Bool)

/-- The ordered record of failure flags strictly before trial `n`. -/
def failureHistory (n : ℕ) (ω : Ω) : Fin n → Bool := fun i => fail i ω

/-- Number of failed trials among the first `n`. -/
def failuresBefore (n : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range n, if fail i ω then 1 else 0

/-- The pointwise half-probability condition on finite histories, without
division by the probability of a history. -/
def BoundedRetryRisk (m : ℕ) : Prop :=
  ∀ n < m, ∀ z : Fin n → Bool,
    let S := Finset.univ.filter (fun ω => failureHistory fail n ω = z)
    (∑ ω ∈ S, if fail n ω then p.prob ω else 0) ≤ (∑ ω ∈ S, p.prob ω) / 2

omit [Fintype Ω] in
private theorem count_agrees (n : ℕ) (z : Fin n → Bool) (ω : Ω)
    (hz : failureHistory fail n ω = z) :
    failuresBefore fail n ω = ∑ i : Fin n, if z i then 1 else 0 := by
  subst z
  rw [failuresBefore, ← Fin.sum_univ_eq_sum_range]
  rfl

private theorem weighted_step (n : ℕ) {m : ℕ} (hn : n < m)
    (h : BoundedRetryRisk p fail m) :
    (∑ ω, 2 ^ failuresBefore fail (n + 1) ω * p.prob ω) ≤
      (3 / 2 : ℝ) * (∑ ω, 2 ^ failuresBefore fail n ω * p.prob ω) := by
  let S (z : Fin n → Bool) := Finset.univ.filter (fun ω => failureHistory fail n ω = z)
  have he (g : Ω → ℝ) : (∑ z, ∑ ω ∈ S z, g ω) = ∑ ω, g ω :=
    Finset.sum_fiberwise_of_maps_to (g := failureHistory fail n)
      (fun _ _ => Finset.mem_univ _) g
  rw [← he, ← he (fun ω => 2 ^ failuresBefore fail n ω * p.prob ω), Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  let a : ℝ := 2 ^ (∑ i : Fin n, if z i then 1 else 0 : ℕ)
  have hold (ω : Ω) (hω : ω ∈ S z) : (2 : ℝ) ^ failuresBefore fail n ω = a := by
    rw [count_agrees fail n z ω (Finset.mem_filter.mp hω).2]
  have hnew (ω : Ω) (hω : ω ∈ S z) :
      2 ^ failuresBefore fail (n + 1) ω * p.prob ω =
        a * (p.prob ω + if fail n ω then p.prob ω else 0) := by
    rw [show failuresBefore fail (n + 1) ω =
      failuresBefore fail n ω + (if fail n ω then 1 else 0) from Finset.sum_range_succ _ n,
      pow_add, hold ω hω]
    cases fail n ω <;> simp; ring
  rw [Finset.sum_congr rfl hnew, Finset.sum_congr rfl
    (show ∀ ω ∈ S z, 2 ^ failuresBefore fail n ω * p.prob ω = a * p.prob ω
      from fun ω hω => by rw [hold ω hω]),
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hf := h n hn z
  change (∑ ω ∈ S z, if fail n ω then p.prob ω else 0) ≤ (∑ ω ∈ S z, p.prob ω) / 2 at hf
  have ha : 0 ≤ a := by unfold a; positivity
  linarith only [mul_le_mul_of_nonneg_left hf ha]

/-- The exponential moment grows by a factor of at most 3/2 at each trial,
even when the failure probabilities depend on the earlier outcomes. -/
theorem retry_history_moment (m : ℕ) (h : BoundedRetryRisk p fail m) :
    (∑ ω, 2 ^ failuresBefore fail m ω * p.prob ω) ≤ (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp [failuresBefore, p.sum_one]
  | succ n ih =>
    rw [pow_succ']
    refine (weighted_step p fail n (Nat.lt_succ_self n) h).trans
      (mul_le_mul_of_nonneg_left (ih ?_) (by norm_num))
    exact fun j hj => h j (by omega)

/-- If every history has next-trial risk at most one half, the probability of
exceeding a budget of 5r operations in 3r trials, with one extra operation per
failure, is less than `exp (−r/13)`. -/
theorem history_retry_budget (r : ℕ) (h : BoundedRetryRisk p fail (3 * r)) :
    (∑ ω ∈ Finset.univ.filter (fun ω => 5 * r < 3 * r + failuresBefore fail (3 * r) ω),
      p.prob ω) < Real.exp (-(r : ℝ) / 13) := by
  refine lt_of_le_of_lt ?_ (retry_ratio_lt_exp r)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ (2 * r + 1) by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ ω, 2 ^ failuresBefore fail (3 * r) ω * p.prob ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun ω _ => ?_
      split
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (p.nonneg _)
      · exact mul_nonneg (by positivity) (p.nonneg _)
    _ ≤ (3 / 2 : ℝ) ^ (3 * r) := retry_history_moment p fail _ h
    _ = _ := by
      rw [pow_mul, pow_add, pow_mul]
      rw [show (3 / 2 : ℝ) ^ 3 = 2 ^ 2 * (27 / 32) by norm_num, mul_pow]
      ring

end Qatlib.Papers.HamLCUSim12.LCUDeferred
