/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SDPBrandao16.MainResults.Sampling
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.SdpOracleSampling

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.SDPBrandao16.MainResults.Sampling
open scoped BigOperators

private def pointLaw : FinDist (Fin 1) where
  prob _ := 1
  nonneg _ := by norm_num
  sum_one := by simp

private def unitCost : Fin 1 → ℝ := fun _ => 1

private def zeroEstimate : Fin 1 → ℝ := fun _ => 0

private def oneDraw : Fin 1 → Fin 1 := fun _ => 0

example : AcceptsCandidate unitCost zeroEstimate oneDraw 0 1 1 0 0 1 := by
  norm_num [AcceptsCandidate, unitCost, zeroEstimate, oneDraw]

example :
    (∑ i, unitCost i * (1 * pointLaw.prob i)) ≤ 1 ∧
    (1 / 8 : ℝ) - 1 / 8 ≤ ∑ i, (1 * pointLaw.prob i) * zeroEstimate i := by
  have h := accepted_candidate_bounds pointLaw unitCost zeroEstimate zeroEstimate
    (1 / 8) 0 1 1 0 0 (1 / 8) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) oneDraw
    (by norm_num [AcceptsCandidate, unitCost, zeroEstimate, oneDraw])
    (by norm_num [pointLaw, zeroEstimate])
    (by norm_num [pointLaw, unitCost])
  simpa using h

example :
    Qatlib.Papers.SDPBrandao16.MainResults.ProbabilityModel.iidProductProb (M := 1)
      pointLaw.prob (fun idx =>
        AcceptsCandidate unitCost zeroEstimate idx 0 1 1 1 0 1 ∧
          ¬ ((∑ i, unitCost i * (1 * pointLaw.prob i)) ≤ 3 ∧
            (-2 : ℝ) ≤ ∑ i, (1 * pointLaw.prob i) * zeroEstimate i)) ≤
      2 * Real.exp (-1 / 2) + 2 * Real.exp (-2) := by
  have h := false_accept_mass (M := 1) pointLaw unitCost zeroEstimate zeroEstimate
    0 0 1 1 1 0 0 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro i; exact ⟨by simp [unitCost], by simp [unitCost]⟩)
    (by intro i; simp [zeroEstimate]) (by intro i; simp [zeroEstimate])
  norm_num [FalseAcceptsCandidate, neg_div] at h ⊢
  exact h

end QatlibTests.SdpOracleSampling
