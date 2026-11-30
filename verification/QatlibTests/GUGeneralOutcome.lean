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
namespace QatlibTests.GUGeneralOutcome
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Qatlib.Concepts.CopyDecision.CollectiveRisk.Data Qatlib.Concepts.CopyDecision.FreshPolicies.Data Qatlib.Concepts.CopyDecision.QubitMeasure.Data Qatlib.Foundations.DecisionRisk.HarmonicError Qatlib.Foundations.DecisionRisk.RiskPartition Qatlib.Papers.SeqQsdJeong26.TrineExample

/-- Complete original source contract for `GeneralQubitPOVM.coarsenRisk_bound`; all model and regularity premises remain explicit. -/
theorem contract_GeneralQubitPOVM_coarsenRisk_bound {Y : Type*} [MeasurableSpace Y]
    (M : GeneralQubitPOVM Y) {m : ℕ} (B : Fin m → Set Y)
    (hB : ∀ a, MeasurableSet (B a)) (hd : Pairwise (fun a b => Disjoint (B a) (B b)))
    (hu : ⋃ a, B a=Set.univ) (r : Fin m → Y)
    (hr : ∀ a, (B a).Nonempty → r a ∈ B a)
    (c : Y → Fin 3 → ℝ) (hm : ∀ i, Measurable (fun y => c y i))
    (hc : ∀ y i, 0 ≤ c y i ∧ c y i ≤ 1) {δ : ℝ}
    (hdiam : ∀ a, ∀ y ∈ B a, ∀ z ∈ B a, ∀ i, |c y i-c z i| ≤ δ)
    (q : Fin 3 → ℝ) (hq : ∀ i, 0 ≤ q i) :
    |(∑ a, ∑ i, (q i*qubitBorn ((M.coarsen B hB hd hu).mats a) (trineState i))*c (r a) i)-
      (∑ i, q i*(∫ y, c y i ∂M.bornMeasure (trineState i)))| ≤ δ*(∑ i, q i) := by
  exact Qatlib.Concepts.CopyDecision.QubitMeasure.Data.GeneralQubitPOVM.coarsenRisk_bound M B hB hd hu r hr c hm hc hdiam q hq

/-- Complete original source contract for `GeneralQubitPOVM.exists_finite_risk_coarsening`; all model and regularity premises remain explicit. -/
theorem contract_GeneralQubitPOVM_exists_finite_risk_coarsening {Y : Type*} [MeasurableSpace Y]
    (M : GeneralQubitPOVM Y) (c : Y → Fin 3 → ℝ)
    (hm : ∀ i, Measurable (fun y => c y i)) (hc : ∀ y i, 0 ≤ c y i ∧ c y i ≤ 1)
    (K : ℕ) (hK : 0 < K) :
    ∃ (m : ℕ) (Λ : POVM (Fin m) (Fin 2)) (r : Fin m → Y),
      ∀ (q : Fin 3 → ℝ), (∀ i, 0 ≤ q i) →
      |(∑ a, ∑ i, (q i*qubitBorn (Λ.mats a) (trineState i))*c (r a) i)-
        (∑ i, q i*(∫ y, c y i ∂M.bornMeasure (trineState i)))| ≤ (1/(K:ℝ))*(∑ i, q i) := by
  exact Qatlib.Concepts.CopyDecision.QubitMeasure.Data.GeneralQubitPOVM.exists_finite_risk_coarsening M c hm hc K hK

/-- Complete original source contract for `generalPolicy_finite_approximation`; all model and regularity premises remain explicit. -/
theorem contract_generalPolicy_finite_approximation {n : ℕ} (P : RawGeneralPolicy.{u} n)
    (hP : GeneralPolicyValid P) (q : Fin 3 → ℝ) (hq : ∀ i, 0 ≤ q i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : FinitePOVMPolicy n,
      |povmPolicyError F q-generalPolicyError P q| ≤ ε*(∑ i, q i) := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.generalPolicy_finite_approximation P hP q hq ε hε

/-- Complete original source contract for `generalPolicyOptimum_eq_finite`; all model and regularity premises remain explicit. -/
theorem contract_generalPolicyOptimum_eq_finite (n : ℕ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 ≤ q i) :
    generalPolicyOptimum n q=finitePOVMOptimum n q := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.generalPolicyOptimum_eq_finite n q hq

/-- Complete original source contract for `physicalRiskSet_optimum`; all model and regularity premises remain explicit. -/
theorem contract_physicalRiskSet_optimum {n : ℕ} (q : Fin 3 → ℝ) (hq : ∀ i, 0 ≤ q i)
    (S : Set ℝ) (hfinite : finitePOVMRisks n q ⊆ S) (hgeneral : S ⊆ generalPolicyRisks n q) :
    sInf S=finitePOVMOptimum n q := by
  exact Qatlib.Concepts.CopyDecision.FreshPolicies.Data.physicalRiskSet_optimum q hq S hfinite hgeneral

end QatlibTests.GUGeneralOutcome
