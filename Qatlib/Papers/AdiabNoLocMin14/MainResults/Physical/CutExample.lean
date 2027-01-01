/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.HoldFlow
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A three-site cut tests the adjacency restriction of equation (31)

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical


open Qatlib.Concepts.GraphLaplacian.LaplacianPsd

namespace ThreeCut

/-- A constant potential of −3 on the path. -/
def cost : Fin 3 → ℝ := fun _ => -3

/-- The uniform normalized state. -/
def flat : Fin 3 → ℝ := fun _ => Real.sqrt (1/3)

/-- The example satisfies the strict sign, normalization, and ground equation. -/
theorem input : (∀ i, cost i < -((SimpleGraph.pathGraph 3).maxDegree:ℝ)) ∧
    (∀ i, 0 < flat i) ∧ (∑ i, flat i^2 = 1) ∧
    IsEigenstate (SimpleGraph.pathGraph 3) cost flat (-3) ∧
    level (SimpleGraph.pathGraph 3) cost = -3 := by
  refine ⟨?_,fun i => by rw [flat]; positivity,?_,?_,unshifted _ (-3)⟩
  · have h : (SimpleGraph.pathGraph 3).maxDegree = 2 := by decide
    intro i
    rw [cost,h]
    norm_num
  · simp [flat]
  · funext i
    rw [hamiltonian_mulVec,degree_eq_mathlib]
    simp [flat,cost]
    ring

/-- Each putative cross pair would contribute exactly one ninth without the adjacency test. -/
theorem pair_weight (i j : Fin 3) : -(flat i*flat j)/(-3) = 1/9 := by
  rw [flat,flat,← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
  norm_num

/-- Across the cut S = {0}, only the edge to site 1 contributes. Counting site 2
as well would double the actual flow. -/
theorem discrepancy :
    (∑ y ∈ ({0} : Finset (Fin 3))ᶜ,
      walkFlux (SimpleGraph.pathGraph 3) cost flat (-3) 0 y) = 1/9 ∧
    (∑ y ∈ ({0} : Finset (Fin 3))ᶜ, -(flat 0*flat y)/(-3)) = 2/9 := by
  have hs : ({0} : Finset (Fin 3))ᶜ = {1,2} := by decide
  rw [hs,Finset.sum_insert (by decide),Finset.sum_singleton,Finset.sum_insert (by decide),
    Finset.sum_singleton,walkFlux_cut _ (by decide : (0:Fin 3) ≠ 1),
    walkFlux_cut _ (by decide : (0:Fin 3) ≠ 2)]
  simp only [pair_weight]
  norm_num [SimpleGraph.pathGraph_adj]

end ThreeCut

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
