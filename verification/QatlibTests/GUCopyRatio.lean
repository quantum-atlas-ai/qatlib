/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SeqQsdJeong26.TrineExample.Counterexample

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace QatlibTests.GUCopyRatio
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Qatlib.Concepts.CopyDecision.CollectiveRisk.Data Qatlib.Concepts.CopyDecision.FreshPolicies.Data Qatlib.Concepts.CopyDecision.QubitMeasure.Data Qatlib.Foundations.DecisionRisk.HarmonicError Qatlib.Foundations.DecisionRisk.RiskPartition Qatlib.Papers.SeqQsdJeong26.TrineExample

/-- Complete original source contract for `causalPolicyOptimum_uniform_asymptotic`; all model and regularity premises remain explicit. -/
theorem contract_causalPolicyOptimum_uniform_asymptotic :
    Tendsto (fun N => causalPolicyOptimum N (fun _ => 1/3)/(1/4:ℝ)^N)
      atTop (𝓝 1) := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.causalPolicyOptimum_uniform_asymptotic

/-- Complete original source contract for `generalCollectiveOptimum_uniform_pos`; all model and regularity premises remain explicit. -/
theorem contract_generalCollectiveOptimum_uniform_pos (N : ℕ) :
    0 < generalCollectiveOptimum N (fun _ => (1/3:ℝ)) := by
  exact Qatlib.Papers.SeqQsdJeong26.TrineExample.generalCollectiveOptimum_uniform_pos N

/-- Complete original source contract for `generalCollectiveOptimum_uniform_asymptotic`; all model and regularity premises remain explicit. -/
theorem contract_generalCollectiveOptimum_uniform_asymptotic :
    Tendsto (fun N => generalCollectiveOptimum N (fun _ => 1/3)/(1/4:ℝ)^N)
      atTop (𝓝 (1/2)) := by
  exact Qatlib.Papers.SeqQsdJeong26.TrineExample.generalCollectiveOptimum_uniform_asymptotic

/-- Complete original source contract for `trine_causal_general_error_ratio`; all model and regularity premises remain explicit. -/
theorem contract_trine_causal_general_error_ratio :
    Tendsto (fun N => causalPolicyOptimum N (fun _ => 1/3)/generalCollectiveOptimum N (fun _ => 1/3))
      atTop (𝓝 2) := by
  exact Qatlib.Papers.SeqQsdJeong26.TrineExample.trine_causal_general_error_ratio

/-- Complete original source contract for `trine_mixture_general_error_ratio`; all model and regularity premises remain explicit. -/
theorem contract_trine_mixture_general_error_ratio :
    Tendsto (fun N => mixtureOptimum N/generalCollectiveOptimum N (fun _ => 1/3)) atTop (𝓝 2) := by
  exact Qatlib.Papers.SeqQsdJeong26.TrineExample.trine_mixture_general_error_ratio

/-- Complete original source contract for `trine_error_ratio_eventually_gt_one`; all model and regularity premises remain explicit. -/
theorem contract_trine_error_ratio_eventually_gt_one :
    ∀ᶠ N : ℕ in atTop, (3/2:ℝ) < mixtureOptimum N/generalCollectiveOptimum N (fun _ => 1/3) := by
  exact Qatlib.Papers.SeqQsdJeong26.TrineExample.trine_error_ratio_eventually_gt_one

/-- Complete original source contract for `sequentialRiskSet_optimum`; all model and regularity premises remain explicit. -/
theorem contract_sequentialRiskSet_optimum {N : ℕ} (S : Set ℝ)
    (hfinite : finitePOVMRisks N (fun _ => 1/3) ⊆ S) (hmixture : S ⊆ mixtureRisks N) :
    sInf S=causalPolicyOptimum N (fun _ => 1/3) := by
  exact Qatlib.Papers.SeqQsdJeong26.TrineExample.sequentialRiskSet_optimum S hfinite hmixture

end QatlibTests.GUCopyRatio
