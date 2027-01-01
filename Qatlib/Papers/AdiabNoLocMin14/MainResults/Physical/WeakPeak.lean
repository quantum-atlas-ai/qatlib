/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Connected strict concavity does not by itself imply connected weak peaks

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical


namespace WeakPeak

open Qatlib.Concepts.GraphLaplacian.LaplacianPsd

/-- A path with two equal coordinates and a strict rise at the end. -/
abbrev path := SimpleGraph.pathGraph 3

/-- The additive potential in the three-site test. -/
def cost : Fin 3 → ℝ := ![0,1,-1/2]

/-- The strictly positive ground vector, up to scale. -/
def wave : Fin 3 → ℝ := ![1,1,2]

/-- The small example is strictly positive throughout. -/
theorem positive (i : Fin 3) : 0 < wave i := by
  fin_cases i <;> norm_num [wave]

/-- The three rows of Hψ = 0. -/
theorem equation : IsEigenstate path cost wave 0 := by
  funext i
  rw [hamiltonian_mulVec,degree_eq_mathlib,← SimpleGraph.card_neighborFinset_eq_degree,
    Pi.smul_apply,zero_smul]
  have h0 : path.neighborFinset 0 = {1} := by decide
  have h1 : path.neighborFinset 1 = {0,2} := by decide
  have h2 : path.neighborFinset 2 = {1} := by decide
  fin_cases i
  · change ((path.neighborFinset 0).card + cost 0) * wave 0 -
      ∑ y ∈ path.neighborFinset 0, wave y = 0
    rw [h0]
    norm_num [wave,cost]
  · change ((path.neighborFinset 1).card + cost 1) * wave 1 -
      ∑ y ∈ path.neighborFinset 1, wave y = 0
    rw [h1]
    norm_num [wave,cost,Finset.sum_insert,Finset.card_insert_of_notMem]
  · change ((path.neighborFinset 2).card + cost 2) * wave 2 -
      ∑ y ∈ path.neighborFinset 2, wave y = 0
    rw [h2]
    norm_num [wave,cost]

/-- The strict concavity set S has exactly one point. -/
theorem singleton : {x | deltaSq path wave x < 0} = {(2 : Fin 3)} := by
  rw [sSet_eq_sublevel path equation positive]
  ext i
  fin_cases i <;> norm_num [cost]

/-- Both endpoints are weak peaks but the middle point cannot be on their plateau. -/
theorem split_peaks : ¬IsSinglePeaked path wave := by
  have h0 : IsLocalMax path wave 0 := by
    intro y h
    rw [SimpleGraph.pathGraph_adj] at h
    have he : y = 1 := Fin.ext (by norm_num at *; omega)
    rw [he]
    norm_num [wave]
  have h2 : IsLocalMax path wave 2 := by
    intro y _
    fin_cases y <;> norm_num [wave]
  intro h
  obtain ⟨p⟩ := h ⟨0,h0⟩ ⟨2,h2⟩
  obtain ⟨⟨j,hj⟩,he⟩ := pathGraph_walk_val_between p 1 (Or.inl (by change 0 ≤ 1 ∧ 1 ≤ 2; decide))
  have he' : j = 1 := Fin.ext he
  subst j
  have hf := hj 2 (pathGraph_adj_of_val_succ rfl)
  norm_num [wave] at hf

/-- This failure concerns only the weakened intermediate assertion on page twelve.
The single-basin hypothesis of Proposition 6 is absent. -/
theorem counterexample : level path cost = 0 ∧ IsEigenstate path cost wave 0 ∧
    (∀ x, 0 < wave x) ∧ (path.induce {x | deltaSq path wave x < 0}).Preconnected ∧
    ¬IsSinglePeaked path wave ∧ ¬IsSingleBasin path cost := by
  refine ⟨(lowest_of_pos equation positive).symm,equation,positive,?_,split_peaks,?_⟩
  · rw [singleton]
    intro x y
    have h : x = y := Subtype.ext (x.property.trans y.property.symm)
    subst y
    exact ⟨.nil⟩
  · exact fun hs => split_peaks (prop5_path_isSinglePeaked cost wave equation positive hs)

end WeakPeak

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
