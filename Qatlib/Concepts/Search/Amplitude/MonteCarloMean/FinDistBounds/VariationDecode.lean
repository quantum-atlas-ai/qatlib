/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteMaximumLikelihood
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteInformationDivergence

@[expose] public section

/-!
# Maximum likelihood from pairwise total variation

For a finite family of observation laws, a total-variation gap controls
the error probability of maximum likelihood on independent records.
Zero individual outcome probabilities are allowed.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence

namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The sum of products of square roots of the two laws' masses. -/
noncomputable def rootOverlap (p q : FinDist X) : ℝ :=
  ∑ x, Real.sqrt (p.prob x) * Real.sqrt (q.prob x)

omit [DecidableEq X] in
/-- A total-variation gap bounds the root overlap by a constant below one. -/
theorem root_overlap_le_of_tv (p q : FinDist X) (δ : ℝ) (hδ : 0 ≤ δ) (h : δ ≤ tv p q) :
    rootOverlap p q ≤ 1 - δ^2/2 := by
  have hsq : δ^2 ≤ tv p q ^ 2 := pow_le_pow_left₀ hδ h 2
  have hdef : hellingerSq p q = 2 - 2 * rootOverlap p q := by
    unfold hellingerSq rootOverlap
    calc
      _ = ∑ x, (p.prob x + q.prob x - 2 * (Real.sqrt (p.prob x) * Real.sqrt (q.prob x))) := by
        apply sum_congr rfl
        intro x _
        nlinarith [Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x)]
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, p.sum_one, q.sum_one, ← mul_sum]
        norm_num
  have := hsq.trans (tv_sq_le_hellinger p q)
  rw [hdef] at this
  linarith

omit [DecidableEq X] in
/-- On a record where the alternative likelihood dominates, the true record
mass is at most the product of the pointwise root overlaps. -/
private theorem record_mass_le_of_likelihood {n : ℕ} (p q : FinDist X) (w : Fin n → X)
    (h : p.probOf w ≤ q.probOf w) :
    p.probOf w ≤ ∏ i, Real.sqrt (p.prob (w i)) * Real.sqrt (q.prob (w i)) := by
  have hp : 0 ≤ p.probOf w := prod_nonneg fun i _ => p.nonneg _
  have hr : 0 ≤ ∏ i, Real.sqrt (p.prob (w i)) * Real.sqrt (q.prob (w i)) :=
    prod_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ hp hr).mp
  rw [← prod_pow]
  simp_rw [mul_pow, Real.sq_sqrt (p.nonneg _), Real.sq_sqrt (q.nonneg _)]
  rw [prod_mul_distrib]
  exact (sq (p.probOf w)).trans_le (mul_le_mul_of_nonneg_left h hp)

omit [DecidableEq X] in
/-- The true probability of records on which an alternative has greater or
equal likelihood is bounded by the one-step overlap to the record length. -/
theorem likelihood_event_le_root_overlap {n : ℕ} (p q : FinDist X) :
    p.probEvent (fun w : Fin n → X => p.probOf w ≤ q.probOf w) ≤ rootOverlap p q ^ n := by
  let weights (w : Fin n → X) : ℝ := ∏ i, Real.sqrt (p.prob (w i)) * Real.sqrt (q.prob (w i))
  calc
    _ ≤ ∑ w with p.probOf w ≤ q.probOf w, weights w := by
      apply sum_le_sum
      intro w hw
      exact record_mass_le_of_likelihood p q w (mem_filter.mp hw).2
    _ ≤ ∑ w, weights w := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro w _ _
      exact prod_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      change (∑ w ∈ Fintype.piFinset (fun _ : Fin n => (univ : Finset X)), weights w) = _
      unfold weights
      rw [sum_prod_piFinset (univ : Finset X)
        (fun (_ : Fin n) x => Real.sqrt (p.prob x) * Real.sqrt (q.prob x))]
      simp [rootOverlap]

omit [DecidableEq X] in
/-- Maximum-likelihood decoding of an independent record has error at most
the number of candidates times the common overlap bound to the record length. -/
theorem likelihood_error_le_of_tv {k n : ℕ} (p : Fin (k+1) → FinDist X)
    (t : Fin (k+1)) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : ∀ c, c ≠ t → δ ≤ tv (p t) (p c)) :
    (p t).probEvent (fun w : Fin n → X => FiniteMaximumLikelihood.decode p w ≠ t) ≤
      ((k+1 : ℕ) : ℝ) * (1 - δ^2/2)^n := by
  let E (c : Fin (k+1)) (w : Fin n → X) := c ≠ t ∧ (p t).probOf w ≤ (p c).probOf w
  have event_le (c : Fin (k+1)) :
      (p t).probEvent (E c) ≤ (1 - δ^2/2)^n := by
    have hbase : 0 ≤ 1 - δ^2/2 := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ1)]
    by_cases hc : c = t
    · simp [FinDist.probEvent, E, hc, pow_nonneg hbase]
    · have hE : (p t).probEvent (E c) =
          (p t).probEvent (fun w : Fin n → X => (p t).probOf w ≤ (p c).probOf w) := by
        simp [FinDist.probEvent, E, hc]
      rw [hE]
      exact (likelihood_event_le_root_overlap (p t) (p c)).trans
        (pow_le_pow_left₀ (sum_nonneg fun x _ =>
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (root_overlap_le_of_tv _ _ δ hδ (h c hc)) n)
  calc
    _ ≤ (p t).probEvent (fun w => ∃ c, E c w) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro w hw
        obtain ⟨hu, ht⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hu, FiniteMaximumLikelihood.decode p w, ht,
          FiniteMaximumLikelihood.decode_maximal p w t⟩
      · intro w _ _
        exact prod_nonneg fun i _ => (p t).nonneg (w i)
    _ ≤ ∑ c, (p t).probEvent (E c) := (p t).union_bound E
    _ ≤ ∑ _ : Fin (k+1), (1 - δ^2/2)^n := sum_le_sum fun c _ => event_le c
    _ = _ := by simp [nsmul_eq_mul]

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
