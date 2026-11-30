/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.MetricSpace.Bounded
public import Qatlib.Papers.GibbsSampling25.MainResults.Model.SourceModel

/-!
# Decay from effective interactions

[CapelGondolfKochanowskiRouze2024], Lemma D.1 and Theorem 2.3 ([arXiv v1](https://arxiv.org/abs/2412.01732v1))
bound matrix conditional mutual information by an exponentially weighted interaction
norm. The operators are represented in a common finite-dimensional Hilbert space with
the Euclidean operator norm on complex matrices. The effective expansion of the padded
marginal logarithms and the uniform weighted interaction bound are inputs.

The limiting-rate result applies to Theorem D.2 once the cluster expansion supplies
unit interaction-norm bounds at rates below the target.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.GibbsSampling25.MainResults.Mcmi

open Qatlib.Papers.GibbsSampling25.MainResults.Model (setDistOf setDistOf_comm)

variable {Λ I : Type*} [Fintype Λ] [DecidableEq Λ] [PseudoMetricSpace Λ]
  [Fintype I] [DecidableEq I]

/-- An effective expansion of the padded marginal log operators at a fixed interaction
norm bound and exponential rate, as used in Lemma D.1. -/
structure EffectiveInteraction (logMarginal : Finset Λ → Matrix I I ℂ) (Δ μ : ℝ) where
  /-- The operator for a marginal region and an interaction support, on the common space. -/
  term : Finset Λ → Finset Λ → Matrix I I ℂ
  /-- A term depends on the marginal region only through its intersection with the support. -/
  local_term : ∀ R X, term R X = term (R ∩ X) X
  /-- Summing all support terms reconstructs the supplied padded marginal logarithm. -/
  expansion : ∀ R, logMarginal R = ∑ X, term R X
  /-- The weighted interaction norm is bounded at every site and for every marginal region. -/
  weighted_bound : ∀ R (x : Λ), ∑ X ∈ Finset.univ.filter (fun X : Finset Λ => x ∈ X),
    ‖term R X‖ * Real.exp (μ * Metric.diam (X : Set Λ)) ≤ Δ

/-- The four padded marginal logarithms defining matrix conditional mutual information. -/
def conditionalLogOperator (logMarginal : Finset Λ → Matrix I I ℂ) (A C D : Finset Λ) :
    Matrix I I ℂ :=
  logMarginal (A ∪ C ∪ D) + logMarginal D - logMarginal (A ∪ D) - logMarginal (C ∪ D)

omit [Fintype Λ] in
/-- The distance between two regions is at most the diameter of a support meeting both. -/
private theorem region_dist_le_diam {A C X : Finset Λ} (hA : (A ∩ X).Nonempty)
    (hC : (C ∩ X).Nonempty) : setDistOf dist A C ≤ Metric.diam (X : Set Λ) := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hC
  rw [Finset.mem_inter] at hx hy
  apply le_trans (b := dist x y)
  · apply csInf_le
    · exact ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact dist_nonneg⟩
    · exact ⟨x, hx.1, y, hy.1, rfl⟩
  · exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx.2 hy.2

omit [Fintype Λ] [PseudoMetricSpace Λ] in
/-- Intersecting a union with a support discards a region disjoint from that support. -/
private theorem union_inter_eq_of_misses {R S X : Finset Λ}
    (h : ¬ (S ∩ X).Nonempty) : (R ∪ S) ∩ X = R ∩ X := by
  rw [Finset.union_inter_distrib_right, Finset.not_nonempty_iff_eq_empty.mp h, Finset.union_empty]

omit [PseudoMetricSpace Λ] in
/-- A nonnegative sum over supports meeting a region is bounded by the sum of their
sitewise contributions, which counts each such support at least once. -/
private theorem sum_supports_le_sum_sites (A : Finset Λ) (supports : Finset (Finset Λ))
    (w : Finset Λ → ℝ) (hw : ∀ X, 0 ≤ w X)
    (hmeets : ∀ X ∈ supports, (A ∩ X).Nonempty) (Δ : ℝ)
    (hbound : ∀ x ∈ A, ∑ X ∈ Finset.univ.filter (fun X => x ∈ X), w X ≤ Δ) :
    ∑ X ∈ supports, w X ≤ (A.card : ℝ) * Δ := by
  classical
  calc
    ∑ X ∈ supports, w X ≤ ∑ X ∈ supports, ∑ x ∈ A, if x ∈ X then w X else 0 := by
      refine Finset.sum_le_sum fun X hX => ?_
      obtain ⟨x, hx⟩ := hmeets X hX
      rw [Finset.mem_inter] at hx
      simpa only [ite_eq_left hx.2] using
        (Finset.single_le_sum (f := fun y => if y ∈ X then w X else 0)
          (fun y _ => by split <;> simp [hw]) hx.1)
    _ = ∑ x ∈ A, ∑ X ∈ supports.filter (fun X => x ∈ X), w X := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _x ∈ A, Δ := by
      refine Finset.sum_le_sum fun x hx => le_trans ?_ (hbound x hx)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun X _ _ => hw X)
    _ = (A.card : ℝ) * Δ := by simp

/-- Lemma D.1 with the cardinality of the first region. Locality cancels supports
missing either separated region before the weighted norm estimate is applied. -/
private theorem conditional_log_decay_left (logMarginal : Finset Λ → Matrix I I ℂ)
    {Δ μ : ℝ} (hμ : 0 ≤ μ) (eff : EffectiveInteraction logMarginal Δ μ)
    (A C D : Finset Λ) :
    ‖conditionalLogOperator logMarginal A C D‖ ≤
      4 * (A.card : ℝ) * Δ * Real.exp (-μ * setDistOf dist A C) := by
  classical
  let supports := Finset.univ.filter (fun X : Finset Λ =>
    (A ∩ X).Nonempty ∧ (C ∩ X).Nonempty)
  let difference := fun X => eff.term (A ∪ C ∪ D) X + eff.term D X -
    eff.term (A ∪ D) X - eff.term (C ∪ D) X
  let weight := fun R X => ‖eff.term R X‖ * Real.exp (μ * Metric.diam (X : Set Λ))
  have cancel : ∀ X : Finset Λ, X ∉ supports → difference X = 0 := by
    intro X hX
    have equal_term (R S : Finset Λ) (hS : ¬ (S ∩ X).Nonempty) :
        eff.term (R ∪ S) X = eff.term R X := by
      rw [eff.local_term (R ∪ S) X, union_inter_eq_of_misses hS, ← eff.local_term R X]
    have hmiss : ¬ (A ∩ X).Nonempty ∨ ¬ (C ∩ X).Nonempty := by
      simpa only [supports, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] using hX
    rcases hmiss with hA | hC
    · have h₁ : eff.term (A ∪ C ∪ D) X = eff.term (C ∪ D) X := by
        rw [show A ∪ C ∪ D = (C ∪ D) ∪ A by ac_rfl, equal_term _ _ hA]
      have h₂ : eff.term (A ∪ D) X = eff.term D X := by
        rw [Finset.union_comm, equal_term _ _ hA]
      simp only [difference, h₁, h₂, add_sub_cancel_right, sub_self]
    · have h₁ : eff.term (A ∪ C ∪ D) X = eff.term (A ∪ D) X := by
        rw [show A ∪ C ∪ D = (A ∪ D) ∪ C by ac_rfl, equal_term _ _ hC]
      have h₂ : eff.term (C ∪ D) X = eff.term D X := by
        rw [Finset.union_comm, equal_term _ _ hC]
      simp only [difference, h₁, h₂, add_sub_cancel_left, sub_self]
  have reconstruct : conditionalLogOperator logMarginal A C D = ∑ X ∈ supports, difference X := by
    simp only [conditionalLogOperator, eff.expansion, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.subset_univ supports) fun X _ hX => cancel X hX).symm
  have sum_weight (R : Finset Λ) : ∑ X ∈ supports, weight R X ≤ (A.card : ℝ) * Δ :=
    sum_supports_le_sum_sites A supports (weight R) (fun _ => by dsimp [weight]; positivity)
      (fun _ hX => (Finset.mem_filter.mp hX).2.1) Δ (fun x _ => eff.weighted_bound R x)
  let decay := Real.exp (-μ * setDistOf dist A C)
  have term_le (R X : Finset Λ) (hX : X ∈ supports) : ‖eff.term R X‖ ≤ decay * weight R X := by
    have hm := (Finset.mem_filter.mp hX).2
    have hd := region_dist_le_diam hm.1 hm.2
    have hexp : 1 ≤ Real.exp (μ * Metric.diam (X : Set Λ) - μ * setDistOf dist A C) :=
      Real.one_le_exp (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hd hμ))
    calc
      ‖eff.term R X‖ ≤ Real.exp (μ * Metric.diam (X : Set Λ) - μ * setDistOf dist A C) *
          ‖eff.term R X‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (norm_nonneg (eff.term R X))
      _ = decay * weight R X := by
        dsimp [decay, weight]
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
  rw [reconstruct]
  calc
    ‖∑ X ∈ supports, difference X‖ ≤ ∑ X ∈ supports, ‖difference X‖ := norm_sum_le _ _
    _ ≤ ∑ X ∈ supports,
        decay * (weight (A ∪ C ∪ D) X + weight D X + weight (A ∪ D) X + weight (C ∪ D) X) := by
      refine Finset.sum_le_sum fun X hX => ?_
      have ht := norm_sub_le
        (eff.term (A ∪ C ∪ D) X + eff.term D X - eff.term (A ∪ D) X) (eff.term (C ∪ D) X)
      have hs := norm_sub_le (eff.term (A ∪ C ∪ D) X + eff.term D X) (eff.term (A ∪ D) X)
      have ha := norm_add_le (eff.term (A ∪ C ∪ D) X) (eff.term D X)
      dsimp only [difference]
      simp only [mul_add]
      linarith [term_le (A ∪ C ∪ D) X hX, term_le D X hX, term_le (A ∪ D) X hX,
        term_le (C ∪ D) X hX]
    _ ≤ _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      calc
        _ ≤ decay * (4 * (A.card : ℝ) * Δ) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith [sum_weight (A ∪ C ∪ D), sum_weight D, sum_weight (A ∪ D), sum_weight (C ∪ D)]
        _ = _ := by ring

/-- Lemma D.1, equation (73). A local effective expansion with weighted interaction
norm at most Δ gives a spectral-norm bound with the smaller of the two region sizes. -/
theorem conditional_log_decay (logMarginal : Finset Λ → Matrix I I ℂ) {Δ μ : ℝ}
    (hμ : 0 ≤ μ) (eff : EffectiveInteraction logMarginal Δ μ) (A C D : Finset Λ) :
    ‖conditionalLogOperator logMarginal A C D‖ ≤
      4 * (↑(min A.card C.card) : ℝ) * Δ * Real.exp (-μ * setDistOf dist A C) := by
  rcases le_total A.card C.card with h | h
  · rw [min_eq_left h]
    exact conditional_log_decay_left logMarginal hμ eff A C D
  · rw [min_eq_right h, setDistOf_comm dist dist_comm A C]
    have hsymm : conditionalLogOperator logMarginal A C D =
        conditionalLogOperator logMarginal C A D := by
      simp only [conditionalLogOperator, Finset.union_comm A C]
      abel
    rw [hsymm]
    exact conditional_log_decay_left logMarginal hμ eff C A D

/-- Theorem 2.3, equation (3). The constants max(4Δ, 1) and 1/μ are
positive and uniform over all choices of regions in the four-log operator. -/
theorem uniform_conditional_log_decay (logMarginal : Finset Λ → Matrix I I ℂ) {Δ μ : ℝ}
    (hμ : 0 < μ) (eff : EffectiveInteraction logMarginal Δ μ) :
    ∃ K ξ : ℝ, 0 < K ∧ 0 < ξ ∧ ∀ A C D : Finset Λ,
      ‖conditionalLogOperator logMarginal A C D‖ ≤
        K * (Fintype.card Λ : ℝ) * Real.exp (-setDistOf dist A C / ξ) := by
  refine ⟨max (4 * Δ) 1, 1 / μ, zero_lt_one.trans_le (le_max_right _ _), one_div_pos.mpr hμ,
    fun A C D => ?_⟩
  have hcard : (↑(min A.card C.card) : ℝ) ≤ (Fintype.card Λ : ℝ) := by
    exact_mod_cast (min_le_left A.card C.card).trans (Finset.card_le_univ A)
  rw [one_div, div_inv_eq_mul, mul_comm (-setDistOf dist A C), mul_neg, ← neg_mul]
  refine (conditional_log_decay logMarginal hμ.le eff A C D).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    4 * (↑(min A.card C.card) : ℝ) * Δ = (4 * Δ) * (↑(min A.card C.card) : ℝ) := by ring
    _ ≤ max (4 * Δ) 1 * (Fintype.card Λ : ℝ) :=
      mul_le_mul (le_max_left _ _) hcard (by positivity) (by positivity)

/-- The limiting-rate step of Theorem D.2. Unit interaction-norm bounds at all
nonnegative rates below the positive target rate give decay at the target rate itself. -/
theorem conditional_log_decay_at_limit (logMarginal : Finset Λ → Matrix I I ℂ)
    {μ : ℝ} (hμ : 0 < μ)
    (eff : ∀ ν : ℝ, 0 ≤ ν → ν < μ → Nonempty (EffectiveInteraction logMarginal 1 ν))
    (A C D : Finset Λ) :
    ‖conditionalLogOperator logMarginal A C D‖ ≤
      4 * (↑(min A.card C.card) : ℝ) * Real.exp (-μ * setDistOf dist A C) := by
  let bound := fun ν : ℝ => 4 * (↑(min A.card C.card) : ℝ) * Real.exp (-ν * setDistOf dist A C)
  have hc : Continuous bound := by fun_prop
  have hclosed : IsClosed {ν | ‖conditionalLogOperator logMarginal A C D‖ ≤ bound ν} :=
    isClosed_le continuous_const hc
  have hsubset : Set.Ico 0 μ ⊆ {ν | ‖conditionalLogOperator logMarginal A C D‖ ≤ bound ν} := by
    intro ν hν
    obtain ⟨e⟩ := eff ν hν.1 hν.2
    simpa only [Set.mem_ofPred_eq, bound, mul_one] using
      conditional_log_decay logMarginal hν.1 e A C D
  apply hclosed.closure_subset_iff.mpr hsubset
  rw [closure_Ico hμ.ne]
  exact ⟨hμ.le, le_rfl⟩

end Qatlib.Papers.GibbsSampling25.MainResults.Mcmi
