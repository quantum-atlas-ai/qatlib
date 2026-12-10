/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.CenterAssignments

@[expose] public section

/-!
# Combining the two stages of a uniform star trial

Theorem 2.2 of [ApersEtAl22] first samples center bits and then
picks neighbors. Conditioning on the center draw, the probability
of preserving the cut is the fraction of safe tuples. Averaging
this finite conditional probability joins Lemma 4.6 and Corollary 4.2.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.StarQuotient.Contraction
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open scoped BigOperators

namespace Qatlib.Papers.StarCut22.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Conditional probability of preserving a shore given the center bits. -/
noncomputable def conditionalSurvival (U : V → Finset V)
    (hU : ∀ v u, u ∈ U v ↔ G.Adj v u) (shore ω : V → Bool) : ℝ :=
  (Fintype.card {pick : (v : V) → ↥(centerOptions U ω v) //
    (assignmentOfChoices U hU ω pick).Survives shore} : ℝ) /
    Fintype.card ((v : V) → ↥(centerOptions U ω v))

/-- One uniform star trial preserves the shore with the constant
probability of Theorem 2.2, given the minimum-cut fraction and
sampling-density hypotheses of Lemma 4.6. -/
theorem one_trial_survival (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (U : V → Finset V) (hU : ∀ v u, u ∈ U v ↔ G.Adj v u) (shore : V → Bool)
    (hn : 2 ≤ Fintype.card V)
    (hhalf : ∀ v, 2 * (((U v).filter fun u => shore u ≠ shore v).card : ℝ) ≤ (U v).card)
    (hsum : ∑ v, (((U v).filter fun u => shore u ≠ shore v).card : ℝ) / (U v).card ≤ 2)
    (hdensity : ∀ v, 1200 * Real.log (Fintype.card V : ℝ) ≤ p * (U v).card) :
    2 / (3 : ℝ)^13 ≤ (centerSample p hp₀ hp₁).expect (conditionalSurvival U hU shore) := by
  let S (v : V) := (U v).filter fun u => shore u ≠ shore v
  let ratio (ω : V → Bool) (v : V) := sampledCount (S v) ω / sampledCount (U v) ω
  let good (ω : V → Bool) := (∀ v, ratio ω v ≤ 2/3) ∧ ∑ v, ratio ω v ≤ 8
  let P : FinDist (V → Bool) := centerSample p hp₀ hp₁
  have hgood : 2/3 ≤ eventMass P good :=
    center_fraction_success p hp₀ hp₁ U S hn (fun v => Finset.filter_subset _ _) hhalf hsum hdensity
  have hsafe (ω : V → Bool) (hg : good ω) : (1/3 : ℝ)^12 ≤ conditionalSurvival U hU shore ω :=
    sampled_assignment_survival U hU ω shore hg.1 hg.2
  have hnonneg (ω : V → Bool) : 0 ≤ conditionalSurvival U hU shore ω := by
    unfold conditionalSurvival
    positivity
  calc
    _ = (2/3 : ℝ) * (1/3 : ℝ)^12 := by norm_num
    _ ≤ eventMass P good * (1/3 : ℝ)^12 := by gcongr
    _ ≤ _ := by
      rw [eventMass, Finset.sum_mul, FinDist.expect]
      calc
        _ ≤ ∑ ω with good ω, P.prob ω * conditionalSurvival U hU shore ω :=
          Finset.sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left
            (hsafe ω (Finset.mem_filter.mp hω).2) (P.nonneg ω))
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => mul_nonneg (P.nonneg ω) (hnonneg ω))

end Qatlib.Papers.StarCut22.MainResults
