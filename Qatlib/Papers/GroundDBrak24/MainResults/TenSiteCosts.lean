/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.RbsNetwork
public import Qatlib.Papers.GroundDBrak24.MainResults.DoiAccounting
public import Qatlib.Papers.GroundDBrak24.MainResults.OpposedSweeps

/-!
# Ten-site warm start and the cost of literal optimization circuits

Page 8 of [GroundDBrak24] describes two first-order segments. We give
the costs for the repeated ascending order of Eq. (49), keeping every
diagonal factor and the complete matrix action. We also count a different
schedule coming from two oppositely ordered sweeps with the middle
layers fused. Agreement of the latter numbers with a reported count
does not identify an experimental scheduler.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.TenSiteCosts

open Qatlib.Concepts.CostModels.Reflection (count pair)
open BondCZ DoiProgram DoiAccounting RbsNetwork

/-- Three warm-start layers on ten physical sites, with the anisotropy
of the numerical XXZ example. The diagonal values can vary at every step. -/
def tenSite (θ : ℕ → ℝ) (B J : ℕ → Fin 10 → ℝ) (order : FormulaOrder) : Setup 10 where
  width := by decide
  even := ⟨5,rfl⟩
  warm := warm (tenEdges 3) θ
  legal := (ten_cost 3 θ).1
  Δ := 1/2
  B := B
  J := J
  order := order
  M := match order with
    | .first => 2
    | .symmetric => 1
  positive := by cases order <;> decide

/-- The verified RBS program contributes exactly 120 CZs, or twelve
per site in the normalized convention of the paper. -/
theorem ten_warm (θ : ℕ → ℝ) (B J : ℕ → Fin 10 → ℝ) (order : FormulaOrder) :
    count pair (tenSite θ B J order).warm = 120 ∧
      czCount (translate (tenSite θ B J order).warm) / 10 = 12 := by
  have h := ten_cost 3 θ
  exact ⟨h.2.1, congrArg (fun a : ℕ => a / 10) h.2.2⟩

/-- The two equal-order first-order segments use 60 CZs per H occurrence.
The unfolded higher-order optimization formula has five and twenty-five
warm starts at depths one and two, respectively. -/
theorem repeated_order_costs (θ : ℕ → ℝ) (B J : ℕ → Fin 10 → ℝ) (r : ℕ → ℝ) (φ : ℝ) :
    let p := tenSite θ B J .first
    p.inputCost = 60 ∧
    czCount (p.circuit (doiHigherWord r φ 1)) = 780 ∧
    czCount (p.circuit (doiHigherWord r φ 2)) = 4080 := by
  intro p
  have hw : count pair p.warm = 120 := (ten_warm θ B J .first).1
  have hc : p.inputCost = 60 := rfl
  rw [higher_cost, higher_cost, evaluationCost, evaluationCost, hw, hc]
  exact ⟨rfl,rfl,rfl⟩

/-- The separate, symmetric schedule uses 45 CZs per H occurrence.
See `OpposedSweeps.fuse_middle` for the exact condition enabling fusion. -/
theorem symmetric_costs (θ : ℕ → ℝ) (B J : ℕ → Fin 10 → ℝ) (r : ℕ → ℝ) (φ : ℝ) :
    let p := tenSite θ B J .symmetric
    p.inputCost = 45 ∧
    czCount (p.circuit (doiHigherWord r φ 1)) = 750 ∧
    czCount (p.circuit (doiHigherWord r φ 2)) = 3900 := by
  intro p
  have hw : count pair p.warm = 120 := (ten_warm θ B J .symmetric).1
  have hc : p.inputCost = 45 := rfl
  rw [higher_cost, higher_cost, evaluationCost, evaluationCost, hw, hc]
  exact ⟨rfl,rfl,rfl⟩

/-- Training for 500 epochs under the RBS shift schedule, followed by
an arbitrary number of actual one-step optimization evaluations. The
optimizer may vary the diagonal coefficients and the signed durations. -/
theorem training_and_refinement (θ : ℕ → ℝ) (offset : ℝ) (trials : ℕ)
    (B J : Fin trials → ℕ → Fin 10 → ℝ) (d : Fin trials → ℕ → Fin 3 → ℝ)
    (h : Fin trials → ℕ → Fin 2 → ℝ) :
    let training := CzAccounting.vqeCost 10 500 (CzAccounting.warmRbsWord 10 3) θ offset
    let p := tenSite θ (fun _ _ => 0) (fun _ _ => 0) .first
    totalCost training p 2 1 trials B J d h = 14400000 + trials * 780 := by
  intro training p
  have hw : count pair p.warm = 120 := (ten_warm _ _ _ _).1
  have hc : p.inputCost = 60 := rfl
  have ht : training = 14400000 := (CzAccounting.table_warm_costs θ offset).1
  rw [total_cost_eq, ht, evaluationCost, hw, hc]
  rfl

end Qatlib.Papers.GroundDBrak24.MainResults.TenSiteCosts
