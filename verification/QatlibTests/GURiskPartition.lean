/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.DecisionRisk.RiskPartition.Partition

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.GURiskPartition
open MeasureTheory
open Qatlib.Foundations.DecisionRisk.RiskPartition

/-- Complete original source contract for `partition_risk_bound`. -/
theorem partition_risk_bound {Y α : Type*} [MeasurableSpace Y] [Fintype α]
    (μ : Measure Y) [IsFiniteMeasure μ] (B : α → Set Y)
    (hB : ∀ a, MeasurableSet (B a)) (hd : Pairwise (fun a b => Disjoint (B a) (B b)))
    (hu : ⋃ a, B a=Set.univ) (r : α → Y)
    (hr : ∀ a, (B a).Nonempty → r a ∈ B a)
    (c : Y → ℝ) (hm : Measurable c) (hc : ∀ y, 0 ≤ c y ∧ c y ≤ 1) {δ : ℝ}
    (hdiam : ∀ a, ∀ y ∈ B a, ∀ z ∈ B a, |c y-c z| ≤ δ) :
    |(∑ a, μ.real (B a)*c (r a))-(∫ y, c y ∂μ)| ≤ δ*μ.real Set.univ := by
  exact Qatlib.Foundations.DecisionRisk.RiskPartition.partition_risk_bound μ B hB hd hu r hr c hm hc hdiam

/-- Complete original source contract for `riskCell_diameter`. -/
theorem riskCell_diameter {Y : Type*} {K : ℕ} (hK : 0 < K)
    (c : Y → Fin 3 → ℝ) (hc : ∀ y i, 0 ≤ c y i)
    {b : Fin 3 → Fin (K+1)} {y z : Y}
    (hy : y ∈ riskCell K c b) (hz : z ∈ riskCell K c b) (i : Fin 3) :
    |c y i-c z i| ≤ 1/(K:ℝ) := by
  exact Qatlib.Foundations.DecisionRisk.RiskPartition.riskCell_diameter hK c hc hy hz i

end QatlibTests.GURiskPartition
