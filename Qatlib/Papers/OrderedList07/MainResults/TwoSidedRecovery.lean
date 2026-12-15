/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Ordered.OrderedBayes.BayesRatioCore.AdaptiveCutUnionBound
public import Mathlib.Data.Fin.Rev

/-!
# Two-sided recovery window for noisy ordered search

[BenOrHassidim2007], Lemma 2.5, uses a heavy posterior cell to center a window.
We bound the probability of missing the true position on either side of that
window in a single truth-driven learner run. The bound uses a finite union of
likelihood-ratio crossings and makes the dependence on the starting prior
explicit. The learner is observed at finite fuel. Its transition count bounds
the charged comparisons, including the possibility of a charged halt
transition. The source asymptotic window size and recursive query rate are
outside this bound.

[Fixed preprint](https://arxiv.org/abs/quant-ph/0703231v2)
-/

@[expose] public section

namespace Qatlib.Papers.OrderedList07.MainResults.TwoSidedRecovery

open Qatlib.Concepts.OrderedBayes.BayesRatioCore
open Qatlib.Concepts.OrderedBayes.BayesRatioCore.AdaptiveCutUnionBound
open Qatlib.Concepts.OrderedBayes.BayesRatioCore.ContractModels.OrderedSearch2007
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open scoped Classical ENNReal BigOperators

/-- Truth lies outside the radius-`l` window centered at the proposed index. -/
def OutsideWindow {n : ℕ} (j u : Fin n) (l : ℕ) : Prop :=
  (j : ℕ) + l < (u : ℕ) ∨ (u : ℕ) + l < (j : ℕ)

/-- Cross-side comparison pairs whose two cells are separated by at most the window radius. -/
noncomputable def nearbyPairs {n : ℕ} (j : Fin n) (l : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun pr => crossSide j pr.1 pr.2 ∧
    (pr.1 : ℕ) ≤ (pr.2 : ℕ) + l ∧ (pr.2 : ℕ) ≤ (pr.1 : ℕ) + l)

/-- Reflect the light-cell averaging estimate to the window immediately after a cell. -/
private theorem following_light_cell {n : ℕ} (a : Fin n → ℝ) (u : Fin n) (l : ℕ)
    (hl : 0 < l) (hroom : (u : ℕ) + l < n) (ha : ∀ i, 0 ≤ a i)
    (hsum : (∑ i, a i) ≤ 1) :
    ∃ v : Fin n, (u : ℕ) < (v : ℕ) ∧ (v : ℕ) ≤ (u : ℕ) + l ∧ a v ≤ 1 / (l : ℝ) := by
  have hrefl : (∑ i : Fin n, a i.rev) = ∑ i, a i := Equiv.sum_comp Fin.revPerm a
  obtain ⟨v, hv, hlight⟩ := window_light_cell_le (fun i => a i.rev) u.rev l hl
    (by simp only [Fin.val_rev]; omega) (fun i => ha i.rev) (by rwa [hrefl])
  refine ⟨v.rev, ?_, ?_, hlight⟩
  · simp only [Fin.val_rev] at hv ⊢
    omega
  · simp only [Fin.val_rev] at hv ⊢
    omega

/-- A heavy cell on either side of the window forces a likelihood-ratio crossing
with some intervening light cell on the same side of the truth. -/
theorem outside_heavy_crossing {n : ℕ} (j u : Fin n) (l : ℕ) (hl : 0 < l)
    (ε : ℝ) (hε : 0 < ε) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : (∑ i, a i) ≤ 1) (hout : OutsideWindow j u l) (hu : ε ≤ a u) :
    ∃ pr ∈ nearbyPairs j l, ε * (l : ℝ) * a pr.2 ≤ a pr.1 := by
  have hpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hratio (v : Fin n) (hv : a v ≤ 1 / (l : ℝ)) : ε * (l : ℝ) * a v ≤ a u := by
    calc
      _ ≤ (ε * (l : ℝ)) * (1 / (l : ℝ)) :=
        mul_le_mul_of_nonneg_left hv (mul_nonneg hε.le hpos.le)
      _ = ε := by rw [mul_assoc, mul_one_div_cancel hpos.ne', mul_one]
      _ ≤ _ := hu
  rcases hout with hright | hleft
  · obtain ⟨v, hjv, hv1, hv2, hcross⟩ :=
      far_heavy_window_crossing j u l hl hright hε a ha hsum hu
    refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hcross⟩
    change crossSide j u v ∧ (u : ℕ) ≤ (v : ℕ) + l ∧ (v : ℕ) ≤ (u : ℕ) + l
    exact ⟨Or.inl ⟨hjv, hv2⟩, by omega, by omega⟩
  · obtain ⟨v, hv1, hv2, hv⟩ := following_light_cell a u l hl (hleft.trans j.isLt) ha hsum
    refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hratio v hv⟩
    change crossSide j u v ∧ (u : ℕ) ≤ (v : ℕ) + l ∧ (v : ℕ) ≤ (u : ℕ) + l
    exact ⟨Or.inr ⟨hv1, by omega⟩, by omega, hv2⟩

/-- On the actual truth-driven run, the event of reporting a heavy center outside
the true window is bounded on both sides by one finite ratio union. The same run
has expected charged transition count at most its fuel. -/
theorem learner_two_sided_window {n : ℕ} (hn : 0 < n) (j : Fin n) (p ε : ℝ)
    (hp : 1 / 2 < p) (hp1 : p < 1) (hε : 0 < ε) (l : ℕ) (hl : 0 < l)
    (prior : Fin n → ℝ) (hpos : ∀ i, 0 < prior i) (hsum : (∑ i, prior i) ≤ 1)
    (fuel : ℕ) :
    let μ := runFor (trueLearnerNext hn j p ε) fuel (Sum.inr prior)
    event μ (fun x => (∃ u, ε ≤ configPosterior x.1 u) ∧
      OutsideWindow j (haltCut hn (configPosterior x.1) ε) l) ≤
      ENNReal.ofReal (cutUnionBound (nearbyPairs j l) prior (ε * (l : ℝ))) ∧
    expectedCost μ ≤ (fuel : ℝ≥0∞) := by
  dsimp only
  refine ⟨?_, runFor_expectedCost_le _ _ _⟩
  refine le_trans (event_mono _ (fun x hx h => ?_))
    (learner_cut_union_event_bound hn j p ε _ (nearbyPairs j l)
      (fun pr hpr => (Finset.mem_filter.mp hpr).2.1) hp hp1
      (mul_pos hε (Nat.cast_pos.mpr hl)) prior hpos hsum fuel)
  have hinv := learner_run_inv hn j p ε hp hp1 (Sum.inr prior) ⟨hpos, hsum⟩ fuel x hx
  exact outside_heavy_crossing j _ l hl ε hε (configPosterior x.1)
    (fun i => (hinv.1 i).le) hinv.2 h.2 (haltCut_heavy hn _ ε h.1)

/-- The zero-one loss of an event. -/
private noncomputable def eventIndicator {α : Type} (E : α → Prop) (x : α) : ℝ≥0∞ :=
  if E x then 1 else 0

/-- The expected zero-one loss is the event probability. -/
private theorem expectation_indicator {α : Type} (μ : PMF α) (E : α → Prop) :
    expectation μ (eventIndicator E) = event μ E :=
  (event_eq μ E).symm

/-- Continue on the window around the learner's heavy cell, or return no answer if
no cell has yet reached the threshold. The recorded costs of both stages add. -/
noncomputable def recoverAfterLearning {n : ℕ} (hn : 0 < n) (j : Fin n)
    (p ε : ℝ) (prior : Fin n → ℝ) (fuel : ℕ)
    (recover : Fin n → CostedLaw (Option (Fin n))) : CostedLaw (Option (Fin n)) :=
  bind (runFor (trueLearnerNext hn j p ε) fuel (Sum.inr prior)) (fun cfg =>
    if ∃ i, ε ≤ configPosterior cfg i then recover (haltCut hn (configPosterior cfg) ε)
    else ret none)

/-- The two-stage execution adds the continuation's expected cost and failure
allowance to the learner's cost and failure bounds. The local continuation
guarantee is needed only on windows containing the truth. -/
theorem recovery_failure_and_cost {n : ℕ} (hn : 0 < n) (j : Fin n) (p ε : ℝ)
    (hp : 1 / 2 < p) (hp1 : p < 1) (hε : 0 < ε) (l : ℕ) (hl : 0 < l)
    (prior : Fin n → ℝ) (hpos : ∀ i, 0 < prior i) (hsum : (∑ i, prior i) ≤ 1)
    (fuel : ℕ) (recover : Fin n → CostedLaw (Option (Fin n))) (δ R : ℝ≥0∞)
    (hlocal : ∀ u, ¬ OutsideWindow j u l → event (recover u) (fun x => x.1 ≠ some j) ≤ δ)
    (hcost : ∀ u, expectedCost (recover u) ≤ R) :
    let μ := runFor (trueLearnerNext hn j p ε) fuel (Sum.inr prior)
    let ν := recoverAfterLearning hn j p ε prior fuel recover
    event ν (fun x => x.1 ≠ some j) ≤
      event μ (fun x => ¬ ∃ u, ε ≤ configPosterior x.1 u) +
        ENNReal.ofReal (cutUnionBound (nearbyPairs j l) prior (ε * (l : ℝ))) + δ ∧
    expectedCost ν ≤ (fuel : ℝ≥0∞) + R := by
  let μ := runFor (trueLearnerNext hn j p ε) fuel (Sum.inr prior)
  let heavy (cfg : Configuration (Fin n → ℝ) (Fin n → ℝ)) := ∃ i, ε ≤ configPosterior cfg i
  let center (cfg : Configuration (Fin n → ℝ) (Fin n → ℝ)) := haltCut hn (configPosterior cfg) ε
  let step (cfg : Configuration (Fin n → ℝ) (Fin n → ℝ)) :=
    if heavy cfg then recover (center cfg) else ret none
  let fail (x : Option (Fin n) × ℕ) := x.1 ≠ some j
  let pending (x : Configuration (Fin n → ℝ) (Fin n → ℝ) × ℕ) := ¬ heavy x.1
  let missed (x : Configuration (Fin n → ℝ) (Fin n → ℝ) × ℕ) :=
    heavy x.1 ∧ OutsideWindow j (center x.1) l
  let windowBound := ENNReal.ofReal (cutUnionBound (nearbyPairs j l) prior (ε * (l : ℝ)))
  have hbound : event μ missed ≤ windowBound ∧ expectedCost μ ≤ (fuel : ℝ≥0∞) :=
    learner_two_sided_window hn j p ε hp hp1 hε l hl prior hpos hsum fuel
  change event (bind μ step) fail ≤ event μ pending + windowBound + δ ∧
    expectedCost (bind μ step) ≤ (fuel : ℝ≥0∞) + R
  constructor
  · have hpoint (x : Configuration (Fin n → ℝ) (Fin n → ℝ) × ℕ) :
        event (charge x.2 (step x.1)) fail ≤
          eventIndicator pending x + eventIndicator missed x + δ := by
      rw [event_charge_general]
      change event (step x.1) fail ≤ _
      by_cases hh : heavy x.1
      · by_cases hu : OutsideWindow j (center x.1) l
        · simpa [eventIndicator, pending, missed, hh, hu] using
            (event_le_one (step x.1) fail).trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ))
        · simpa [step, eventIndicator, pending, missed, hh, hu] using hlocal (center x.1) hu
      · simpa [eventIndicator, pending, missed, hh] using
          (event_le_one (step x.1) fail).trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ))
    unfold Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind
    rw [event_bind_general]
    refine (expectation_le_of_forall hpoint).trans ?_
    rw [expectation_add, expectation_add, expectation_const,
      expectation_indicator, expectation_indicator]
    exact add_le_add_left (add_le_add_right hbound.1 (event μ pending)) δ
  · rw [expectedCost_bind]
    refine add_le_add hbound.2 ?_
    calc
      _ ≤ expectation μ (fun _ => R) := by
        refine expectation_le_of_forall (fun x => ?_)
        by_cases hh : heavy x.1
        · simpa [step, hh] using hcost (center x.1)
        · simp [step, hh]
      _ = R := expectation_const _ _

end Qatlib.Papers.OrderedList07.MainResults.TwoSidedRecovery
