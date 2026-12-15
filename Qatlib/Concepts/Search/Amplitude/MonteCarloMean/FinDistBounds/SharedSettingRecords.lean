/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
import Mathlib.Tactic

/-!
# Independent shots at one random setting

The setting is drawn once. Conditional record laws may depend on that setting
and may differ between the two preparations. [ElbenRandMeas19], §II.A and
§IV.C, uses such pairs. [ZhouLiuMulti23], Algorithm 1 and Theorem 1, uses
blocks of K shots at each of M independently drawn settings.
-/

@[expose] public section

namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

variable {S A B : Type} [Fintype S] [Fintype A] [Fintype B]

/-- The two conditional records retain their single shared setting. -/
noncomputable def sharedSettingPair (μ : FinDist S) (p : S → FinDist A) (q : S → FinDist B) :
    FinDist (S × A × B) :=
  jointLaw μ (fun u => (p u).independentPair (q u))

/-- The retained triple carries one setting probability and two conditional factors. -/
theorem shared_setting_pair_prob (μ : FinDist S) (p : S → FinDist A) (q : S → FinDist B)
    (u : S) (a : A) (b : B) :
    (sharedSettingPair μ p q).prob (u,a,b) = μ.prob u*((p u).prob a*(q u).prob b) := rfl

/-- The expectation over a retained setting is the average of conditional expectations. -/
private theorem setting_expect {X : Type} [Fintype X] (μ : FinDist S)
    (p : S → FinDist X) (f : S × X → ℝ) :
    (jointLaw μ p).expect f = μ.expect (fun u => (p u).expect (fun x => f (u,x))) := by
  simp only [FinDist.expect, jointLaw, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Expectation of an ordered pair score, allowing different first and second preparations. -/
theorem shared_setting_pair_expect (μ : FinDist S) (p : S → FinDist A) (q : S → FinDist B)
    (f : S → A → B → ℝ) :
    (sharedSettingPair μ p q).expect (fun z => f z.1 z.2.1 z.2.2) =
      μ.expect (fun u => (p u).expect (fun a => (q u).expect (f u a))) := by
  rw [sharedSettingPair, setting_expect]
  simp only [FinDist.expect, Fintype.sum_prod_type, FinDist.independentPair_prob, Finset.mul_sum, mul_assoc]

/-- Products factor inside the setting average. The marginal records need not be independent. -/
theorem shared_setting_product (μ : FinDist S) (p : S → FinDist A) (q : S → FinDist B)
    (f : S → A → ℝ) (g : S → B → ℝ) :
    (sharedSettingPair μ p q).expect (fun z => f z.1 z.2.1*g z.1 z.2.2) =
      μ.expect (fun u => (p u).expect (f u)*(q u).expect (g u)) := by
  rw [shared_setting_pair_expect μ p q (fun u a b => f u a*g u b)]
  apply congrArg μ.expect
  funext u
  unfold FinDist.expect
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

variable [DecidableEq A]

/-- A single experiment records a setting and all K conditionally independent shots. -/
noncomputable def settingShots (μ : FinDist S) (p : S → FinDist A) (K : ℕ) :
    FinDist (S × (Fin K → A)) :=
  jointLaw μ (fun u => independentSampleLaw (fun _ : Fin K => p u))

/-- The statistic computed by averaging the K scores within one setting. -/
noncomputable def groupAverage (f : S → A → ℝ) {K : ℕ} (z : S × (Fin K → A)) : ℝ :=
  FinDist.avg (f z.1) z.2

/-- The record average has the single-shot mean for any positive shot count. -/
private theorem iid_mean {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X) (f : X → ℝ) {K : ℕ} (hK : 0<K) :
    (independentSampleLaw (fun _ : Fin K => p)).expect (FinDist.avg f) = p.expect f :=
  p.expect_avg f hK

/-- The variance of a fresh-record average is the population variance divided by the number of shots. -/
private theorem iid_variance {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X) (f : X → ℝ) {K : ℕ} (hK : 0<K) :
    (independentSampleLaw (fun _ : Fin K => p)).variance (FinDist.avg f) = p.variance f / K := by
  unfold FinDist.variance
  rw [iid_mean p f hK]
  exact p.expect_avg_sub_sq f hK

/-- The mean of one group's measured average equals the setting-averaged conditional mean. -/
theorem group_mean (μ : FinDist S) (p : S → FinDist A) (f : S → A → ℝ)
    {K : ℕ} (hK : 0<K) :
    (settingShots μ p K).expect (groupAverage f) = μ.expect (fun u => (p u).expect (f u)) := by
  unfold settingShots groupAverage
  rw [setting_expect]
  simp only [fun u => iid_mean (p u) (f u) hK]

variable [DecidableEq S]

/-- For M independent settings and K shots per setting the exact variance
contains the single-shot second moment and the two-shot same-setting moment. -/
theorem multi_shot_variance (μ : FinDist S) (p : S → FinDist A) (f : S → A → ℝ)
    {M K : ℕ} (hM : 0<M) (hK : 0<K) :
    (independentSampleLaw (fun _ : Fin M => settingShots μ p K)).variance
      (FinDist.avg (groupAverage f)) =
    ((μ.expect (fun u => (p u).expect (fun a => f u a ^ 2)))/(K:ℝ) +
      (1-1/(K:ℝ))*(sharedSettingPair μ p p).expect (fun z => f z.1 z.2.1*f z.1 z.2.2) -
      (μ.expect (fun u => (p u).expect (f u)))^2)/(M:ℝ) := by
  rw [iid_variance (settingShots μ p K) (groupAverage f) hM, FinDist.variance_eq_expect_sq_sub, group_mean μ p f hK,
    shared_setting_product]
  congr 2
  change (jointLaw μ _).expect (fun z => (FinDist.avg (f z.1) z.2)^2) = _
  rw [setting_expect]
  have hsecond (u : S) :
      (independentSampleLaw (fun _ : Fin K => p u)).expect (fun x => (FinDist.avg (f u) x)^2) =
        (p u).expect (fun a => f u a ^ 2)/(K:ℝ) + (1-1/(K:ℝ))*((p u).expect (f u))^2 := by
    have h := (independentSampleLaw (fun _ : Fin K => p u)).variance_eq_expect_sq_sub (FinDist.avg (f u))
    rw [iid_variance _ _ hK, iid_mean _ _ hK, FinDist.variance_eq_expect_sq_sub] at h
    linear_combination -h
  simp_rw [hsecond]
  unfold FinDist.expect
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  ring

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
