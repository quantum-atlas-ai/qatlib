/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.LearningGraphs.FlowComplexity.AdversaryGram
import Qatlib.Concepts.LearningGraphs.FlowComplexity.SymmetricStages
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Learning-graph consumer tests

The promise contains the all-zero input and the two strings with exactly one set bit.
Each positive input routes to a different singleton certificate. A separate stage
exercises nontrivial speciality with paths of length three.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.LearningGraphFlowComplexityRegression

open Qatlib.Concepts.LearningGraphs.FlowComplexity

private def input (x : Fin 3) (i : Fin 2) : Bool := decide (x.val = i.val + 1)

private def accepts (x : Fin 3) : Bool := decide (x ≠ 0)

private def leaf (e : Fin 2) : Fin 3 := e.succ

private def graph : LearningGraph (Fin 2) (Fin 3) (Fin 2) where
  root := 0
  loaded := Fin.cases ∅ (fun e => {e})
  tail _ := 0
  head := leaf
  query e := e
  root_empty := rfl
  fresh e := by simp
  head_loaded e := by simp [leaf]
  weight _ := 1
  weight_pos _ := by norm_num

/-- Input one belongs to the positive promise domain. -/
local instance : Nonempty {x // accepts x = true} :=
  ⟨⟨1, rfl⟩⟩

private noncomputable def flow (x : {x // accepts x = true}) :
    CertificateFlow graph input accepts x.1 := by
  classical
  refine
    { mass := fun e => if x.1 = leaf e then 1 else 0
      absorbed := fun v => if x.1 = v then 1 else 0
      mass_nonneg := fun e => by split_ifs <;> norm_num
      absorbed_nonneg := fun v => by split_ifs <;> norm_num
      absorbed_certificate := ?_
      balance := ?_ }
  · intro v hv y h
    have hxv : x.1 = v := by
      by_contra hne
      exact hv (ite_eq_right hne)
    subst v
    have hx := x.property
    generalize hx' : x.val = z at hx h ⊢
    fin_cases z
    · contradiction
    · have hh := h 0 (by decide)
      fin_cases y <;> first | exact rfl | contradiction
    · have hh := h 1 (by decide)
      fin_cases y <;> first | exact rfl | contradiction
  · intro v
    have hx := x.property
    generalize hx' : x.val = z at hx ⊢
    fin_cases z
    · contradiction
    · fin_cases v <;> norm_num [endpointFlux, graph, leaf, Fin.sum_univ_two]
    · fin_cases v <;> norm_num [endpointFlux, graph, leaf, Fin.sum_univ_two]

/-- The promised problem has both outputs, with the two positive inputs using different arcs. -/
theorem distinct_certificate_routes :
    accepts 0 = false ∧ accepts 1 = true ∧ accepts 2 = true ∧
    (flow ⟨1, rfl⟩).mass 0 = 1 ∧ (flow ⟨2, rfl⟩).mass 0 = 0 := by
  norm_num [accepts, flow, leaf]

/-- Each positive input sends a unit of mass through just one unit-weight arc. -/
private theorem positive_cost (x : {x // accepts x = true}) :
    graph.positiveCost (flow x).mass = 1 := by
  have hx := x.property
  change graph.positiveCost (fun e => if x.val = leaf e then 1 else 0) = 1
  generalize hx' : x.val = z at hx ⊢
  fin_cases z
  · contradiction
  · norm_num [LearningGraph.positiveCost, graph, leaf, Fin.sum_univ_two]
  · norm_num [LearningGraph.positiveCost, graph, leaf, Fin.sum_univ_two]

/-- Both unit-weight arcs contribute to the negative cost. -/
private theorem negative_cost : graph.negativeCost = 2 := by
  norm_num [LearningGraph.negativeCost, graph, Fin.sum_univ_two]

/-- The two-route graph gives an adversary certificate with budget two. -/
theorem branching_adversary_budget :
    DualAdversaryFeasible input accepts (queryGram graph input accepts flow) 2 := by
  have hpos : graph.worstPositiveCost (fun x => (flow x).mass) ≤ 2 :=
    ciSup_le (fun x => (positive_cost x).le.trans (by norm_num))
  obtain ⟨hpsd, hsep, hdiag⟩ := query_gram_feasible graph input accepts flow
  exact ⟨hpsd, hsep, fun x => (hdiag x).trans (max_le negative_cost.le hpos)⟩

/-- Balancing the two arc weights improves the dual budget from two to square root of two. -/
theorem balanced_adversary_budget :
    ∃ Z, DualAdversaryFeasible input accepts Z (Real.sqrt 2) := by
  have hneg : 0 < graph.negativeCost := by rw [negative_cost]; norm_num
  simpa [negative_cost] using exists_dual_adversary_feasible_geometric graph input accepts flow
    1 hneg (by norm_num) (fun x => (positive_cost x).le)

/-- A nontrivial stage with four transitions, one used per input, has budget six. -/
theorem positive_stage_budget :
    ∃ w : ℝ, 0 < w ∧ stageNegativeCost (fun _ : Fin 4 => 3) w ≤ 6 ∧
      ∀ x : Fin 2, stagePositiveCost (fun _ : Fin 4 => 3) w
        (fun e => if e = x.castLE (by decide) then 1 else 0) ≤ 6 := by
  have h := exists_weight_stage_cost_le (fun _ : Fin 4 => 3) 3 1 (by decide)
    (fun x : Fin 2 => {x.castLE (by decide : 2 ≤ 4)})
    (fun _ => Finset.card_singleton _) (fun _ => le_rfl)
  have hs : Real.sqrt (speciality (Fin 4) 1) = 2 := by
    norm_num [speciality]
  simpa only [hs, Nat.cast_ofNat, show (3 : ℝ) * 2 = 6 by norm_num, Nat.cast_one, inv_one,
    Finset.mem_singleton] using h

#print axioms distinct_certificate_routes
#print axioms branching_adversary_budget
#print axioms balanced_adversary_budget
#print axioms positive_stage_budget
#print axioms LearningGraph.positive_cost_eq_norm_sq
#print axioms query_gram_objective_eq

end QatlibTests.LearningGraphFlowComplexityRegression
