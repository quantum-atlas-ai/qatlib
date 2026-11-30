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
namespace QatlibTests.GUCollectiveRisk
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Qatlib.Concepts.CopyDecision.CollectiveRisk.Data Qatlib.Concepts.CopyDecision.FreshPolicies.Data Qatlib.Concepts.CopyDecision.QubitMeasure.Data Qatlib.Foundations.DecisionRisk.HarmonicError Qatlib.Foundations.DecisionRisk.RiskPartition Qatlib.Papers.SeqQsdJeong26.TrineExample

/-- Complete original source contract for `trine_copies_gram`; all model and regularity premises remain explicit. -/
theorem contract_trine_copies_gram (N : ℕ) (i j : Fin 3) :
    inner ℂ (copyState N (trineState i)) (copyState N (trineState j))=
      ((if i=j then 1 else trineSignedOverlap N:ℝ):ℂ) := by
  exact Qatlib.Concepts.CopyDecision.CollectiveRisk.Data.trine_copies_gram N i j

/-- Complete original source contract for `trineCollectivePOVM_error_rational`; all model and regularity premises remain explicit. -/
theorem contract_trineCollectivePOVM_error_rational (n : ℕ) :
    jointError (trineCollectivePOVM n) (fun _ => (1:ℝ)/3)=
      2*(trineSignedOverlap (n+2))^2/
        (Real.sqrt (1+2*trineSignedOverlap (n+2))+Real.sqrt (1-trineSignedOverlap (n+2)))^2 := by
  exact Qatlib.Concepts.CopyDecision.CollectiveRisk.Data.trineCollectivePOVM_error_rational n

/-- Complete original source contract for `collectiveOptimum_uniform_lower`; all model and regularity premises remain explicit. -/
theorem contract_collectiveOptimum_uniform_lower (N : ℕ) :
    (1/4:ℝ)^N/(2*(1+(1/2:ℝ)^N)) ≤ collectiveOptimum N (fun _ => 1/3) := by
  exact Qatlib.Concepts.CopyDecision.CollectiveRisk.Data.collectiveOptimum_uniform_lower N

/-- Complete original source contract for `GeneralJointPOVM.randomized_finite_approximation`; all model and regularity premises remain explicit. -/
theorem contract_GeneralJointPOVM_randomized_finite_approximation {N : ℕ} {Y : Type} [MeasurableSpace Y]
    (M : GeneralJointPOVM N Y) (p : Y → TerminalDecision)
    (meas : ∀ i, Measurable (fun y => (p y).prob i))
    (q : Fin 3 → ℝ) (hq : ∀ i, 0 ≤ q i) (ε : ℝ) (hε : 0 < ε) :
    ∃ Λ : POVM (Fin 3) (Fin N → Fin 2),
      |jointError Λ q-M.randomizedError p q| ≤ ε*(∑ i, q i) := by
  exact Qatlib.Concepts.CopyDecision.CollectiveRisk.Data.GeneralJointPOVM.randomized_finite_approximation M p meas q hq ε hε

/-- Complete original source contract for `generalCollectiveOptimum_eq_finite`; all model and regularity premises remain explicit. -/
theorem contract_generalCollectiveOptimum_eq_finite (N : ℕ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 ≤ q i) :
    generalCollectiveOptimum N q=collectiveOptimum N q := by
  exact Qatlib.Concepts.CopyDecision.CollectiveRisk.Data.generalCollectiveOptimum_eq_finite N q hq

end QatlibTests.GUCollectiveRisk
