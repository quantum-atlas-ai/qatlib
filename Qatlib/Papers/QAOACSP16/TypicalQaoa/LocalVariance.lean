/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Instance variance from local clause dependencies

[LinZhu2016TypicalQAOA], Section 4.3, equations (4.32)–(4.33)
([arXiv:1601.01744v1](https://arxiv.org/pdf/1601.01744v1#page=12)).
Each clause score is the expected satisfaction of that clause on one sampled
instance. We expand the variance into covariances and bound the number of
nonzero terms by counting clause incidences with the relevant variables.
The quantum circuit supplies the locality and factorization hypotheses.
-/

@[expose] public section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators
open Finset

namespace Qatlib.Papers.QAOACSP16.TypicalQaoa

variable {Ω : Type} [Fintype Ω]

/-- The covariance of two real scores over the random instance. -/
noncomputable def scoreCovariance (law : FinDist Ω) (a b : Ω → ℝ) : ℝ :=
  law.expect (fun ω => a ω * b ω) - law.expect a * law.expect b

/-- The variance of the sum of clause scores is the sum of all ordered covariances. -/
theorem variance_sum_eq_sum_covariance {ι : Type*} [Fintype ι] [DecidableEq Ω]
    (law : FinDist Ω) (score : ι → Ω → ℝ) :
    law.variance (fun ω => ∑ i, score i ω) =
      ∑ i, ∑ j, scoreCovariance law (score i) (score j) := by
  rw [FinDist.variance_eq_expect_sq_sub law (fun ω => ∑ i, score i ω), expect_sum law score]
  have hs (ω : Ω) : (∑ i, score i ω) ^ 2 = ∑ i, ∑ j, score i ω * score j ω := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [hs, expect_sum]
  simp only [scoreCovariance, Finset.sum_sub_distrib]
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Scores in the unit interval have covariance at most one. -/
theorem scoreCovariance_le_one (law : FinDist Ω) (a b : Ω → ℝ)
    (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) (hb : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) :
    scoreCovariance law a b ≤ 1 := by
  have hnonneg (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ law.expect f :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (law.nonneg ω) (hf ω)
  have hab : law.expect (fun ω => a ω * b ω) ≤ 1 := by
    rw [← law.sum_one]
    apply Finset.sum_le_sum
    intro ω _
    calc
      law.prob ω * (a ω * b ω) ≤ law.prob ω * 1 :=
        mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul (ha ω).2 (hb ω).2 (hb ω).1 zero_le_one) (law.nonneg ω)
      _ = law.prob ω := mul_one _
  exact (sub_le_self _ (mul_nonneg (hnonneg a fun ω => (ha ω).1)
    (hnonneg b fun ω => (hb ω).1))).trans hab

/-- Counting distinct linked clauses via incidences overcounts repeated memberships. -/
theorem linked_card_le {V C : Type*} [DecidableEq C] (relevant : Finset V)
    (clausesAt : V → Finset C) {degree : ℕ} (hdegree : ∀ v, (clausesAt v).card ≤ degree) :
    (relevant.biUnion clausesAt).card ≤ relevant.card * degree := by
  calc
    (relevant.biUnion clausesAt).card ≤ ∑ v ∈ relevant, (clausesAt v).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ relevant, degree := Finset.sum_le_sum fun v _ => hdegree v
    _ = relevant.card * degree := by simp

/-- Bound the instance variance by counting the linked clauses for each of the
`m` scores. For Eq. (4.33) the relevant-variable bound is `k (k-1) D+k`
and the per-variable incidence bound is `D+1`. -/
theorem local_clause_variance_bound {V : Type*} [DecidableEq Ω] {m width degree : ℕ}
    (law : FinDist Ω) (score : Fin m → Ω → ℝ) (relevant : Fin m → Finset V)
    (clausesAt : V → Finset (Fin m)) (hrange : ∀ i ω, 0 ≤ score i ω ∧ score i ω ≤ 1)
    (hwidth : ∀ i, (relevant i).card ≤ width) (hdegree : ∀ v, (clausesAt v).card ≤ degree)
    (hind : ∀ i j, j ∉ (relevant i).biUnion clausesAt →
      law.expect (fun ω => score i ω * score j ω) = law.expect (score i) * law.expect (score j)) :
    law.variance (fun ω => ∑ i, score i ω) ≤ (m : ℝ) * (width : ℝ) * degree := by
  classical
  rw [variance_sum_eq_sum_covariance, mul_assoc]
  calc
    (∑ i, ∑ j, scoreCovariance law (score i) (score j)) ≤
        ∑ _ : Fin m, (width : ℝ) * degree := by
      apply Finset.sum_le_sum
      intro i _
      let linked := (relevant i).biUnion clausesAt
      have hzero (j : Fin m) (hj : j ∉ linked) :
          scoreCovariance law (score i) (score j) = 0 := by
        rw [scoreCovariance, hind i j hj, sub_self]
      have hrestrict : (∑ j, scoreCovariance law (score i) (score j)) =
          ∑ j ∈ linked, scoreCovariance law (score i) (score j) :=
        (Finset.sum_subset (Finset.subset_univ linked) fun j _ hj => hzero j hj).symm
      rw [hrestrict]
      calc
        (∑ j ∈ linked, scoreCovariance law (score i) (score j)) ≤ ∑ _ ∈ linked, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => scoreCovariance_le_one law _ _ (hrange i) (hrange j)
        _ = (linked.card : ℝ) := by simp
        _ ≤ (width : ℝ) * degree := by
          exact_mod_cast (linked_card_le (relevant i) clausesAt hdegree).trans
            (Nat.mul_le_mul_right degree (hwidth i))
    _ = (m : ℝ) * ((width : ℝ) * degree) := by simp [nsmul_eq_mul]

end Qatlib.Papers.QAOACSP16.TypicalQaoa
