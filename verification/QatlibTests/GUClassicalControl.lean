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
namespace QatlibTests.GUClassicalControl
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Qatlib.Concepts.CopyDecision.CollectiveRisk.Data Qatlib.Concepts.CopyDecision.FreshPolicies.Data Qatlib.Concepts.CopyDecision.QubitMeasure.Data Qatlib.Foundations.DecisionRisk.HarmonicError Qatlib.Foundations.DecisionRisk.RiskPartition Qatlib.Papers.SeqQsdJeong26.TrineExample

/-- Complete original source contract for `CausalPolicy.validAndMeasurable`; all model and regularity premises remain explicit. -/
theorem contract_CausalPolicy_validAndMeasurable {n : ℕ} {H : Type} [MeasurableSpace H]
    (P : CausalPolicy n H) :
    (∀ h, GeneralPolicyValid (P.toRaw h)) ∧
      (∀ i, Measurable (fun h => generalLabelRisk (P.toRaw h) i)) := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.CausalPolicy.validAndMeasurable P

/-- Complete original source contract for `CausalPolicy.error_eq_raw`; all model and regularity premises remain explicit. -/
theorem contract_CausalPolicy_error_eq_raw {n : ℕ} {H : Type} [MeasurableSpace H]
    (P : CausalPolicy n H) (h : H) (q : Fin 3 → ℝ) :
    causalPolicyError P h q=generalPolicyError (P.toRaw h) q := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.CausalPolicy.error_eq_raw P h q

/-- Complete original source contract for `causalPolicyOptimum_eq_finite`; all model and regularity premises remain explicit. -/
theorem contract_causalPolicyOptimum_eq_finite (n : ℕ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 ≤ q i) :
    causalPolicyOptimum n q=finitePOVMOptimum n q := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.causalPolicyOptimum_eq_finite n q hq

/-- Complete original source contract for `StoppingPolicy.toCausal_labelRisk`; all model and regularity premises remain explicit. -/
theorem contract_StoppingPolicy_toCausal_labelRisk {n : ℕ} {H : Type} [MeasurableSpace H]
    (P : StoppingPolicy n H) (h : H) (i : Fin 3) :
    causalLabelRisk P.toCausal h i=stoppingLabelRisk P h i := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.StoppingPolicy.toCausal_labelRisk P h i

/-- Complete original source contract for `causalPolicy_family_uniform_lower`; all model and regularity premises remain explicit. -/
theorem contract_causalPolicy_family_uniform_lower {n : ℕ} {S : Type} [MeasurableSpace S]
    {H : S → Type} [∀ s, MeasurableSpace (H s)]
    (P : (s : S) → CausalPolicy (n+1) (H s)) (h : (s : S) → H s)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (meas : Measurable (fun s => causalPolicyError (P s) (h s) (fun _ => 1/3))) :
    (1/4:ℝ)^(n+1)/(1+(1/2:ℝ)^n) ≤
      ∫ s, causalPolicyError (P s) (h s) (fun _ => 1/3) ∂ν := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.causalPolicy_family_uniform_lower P h ν meas

/-- Complete original source contract for `mixtureOptimum_eq_causal`; all model and regularity premises remain explicit. -/
theorem contract_mixtureOptimum_eq_causal (N : ℕ) : mixtureOptimum N=causalPolicyOptimum N (fun _ => 1/3) := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.mixtureOptimum_eq_causal N

end QatlibTests.GUClassicalControl
