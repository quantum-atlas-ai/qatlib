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
namespace QatlibTests.GUAdaptiveWitness
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Qatlib.Concepts.CopyDecision.CollectiveRisk.Data Qatlib.Concepts.CopyDecision.FreshPolicies.Data Qatlib.Concepts.CopyDecision.QubitMeasure.Data Qatlib.Foundations.DecisionRisk.HarmonicError Qatlib.Foundations.DecisionRisk.RiskPartition Qatlib.Papers.SeqQsdJeong26.TrineExample

/-- Complete original source contract for `binaryAdaptive_error`; all model and regularity premises remain explicit. -/
theorem contract_binaryAdaptive_error (n : ℕ) (i j : Fin 3) (hij : i≠j)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    povmPolicyError (binaryAdaptive n i j hij p q hp hq) (pairPrior i j p q)=binaryRisk n p q := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.binaryAdaptive_error n i j hij p q hp hq

/-- Complete original source contract for `antiTrineAdaptive_error`; all model and regularity premises remain explicit. -/
theorem contract_antiTrineAdaptive_error (n : ℕ) :
    povmPolicyError (antiTrineAdaptive n) (fun _ => (1:ℝ)/3)=
      (1-Real.sqrt (1-(1/4:ℝ)^n))/2 := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.antiTrineAdaptive_error n

/-- Complete original source contract for `causalPolicyOptimum_uniform_upper`; all model and regularity premises remain explicit. -/
theorem contract_causalPolicyOptimum_uniform_upper (n : ℕ) :
    causalPolicyOptimum (n+1) (fun _ => (1:ℝ)/3) ≤ (1-Real.sqrt (1-(1/4:ℝ)^n))/2 := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.causalPolicyOptimum_uniform_upper n

end QatlibTests.GUAdaptiveWitness
