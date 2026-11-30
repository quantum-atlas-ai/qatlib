/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GibbsSampling25.MainResults.Mcmi.EffectiveInteractionDecay

/-!
# Effective-interaction decay consumer

An expansion places a nonzero matrix on the joint support of two sites at distance
one. The fixture has unit interaction bound and applies all three public decay
theorems to the resulting four-log operator.
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Papers.GibbsSampling25.MainResults.Mcmi
open Qatlib.Papers.GibbsSampling25.MainResults.Model (setDistOf)

namespace QatlibTests.GibbsSamplingEffectiveDecay

noncomputable local instance : PseudoMetricSpace (Fin 2) :=
  PseudoMetricSpace.induced (fun x : Fin 2 => (x.val : ℝ)) inferInstance

/-- A scaled rank-one projection with spectral norm exp(-1). -/
private noncomputable def coupling : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (Pi.single 0 (↑(Real.exp (-1)) : ℂ))

/-- The Euclidean operator norm of the scaled projection is its positive eigenvalue. -/
private theorem norm_coupling : ‖coupling‖ = Real.exp (-1) := by
  rw [coupling, Matrix.l2_opNorm_diagonal, Pi.norm_single, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- The two-site interaction survives precisely in the marginal containing both sites. -/
private noncomputable def marginalLog (R : Finset (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  if R = Finset.univ then coupling else 0

/-- The sole interaction support is the full pair of sites. -/
private noncomputable def interaction (R X : Finset (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  if X = Finset.univ then marginalLog R else 0

/-- The two sites are at distance one and the diameter of the pair is at most one. -/
private theorem diameter_le : Metric.diam (Set.univ : Set (Fin 2)) ≤ 1 := by
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  intro x _ y _
  fin_cases x <;> fin_cases y <;> change dist (_ : ℝ) _ ≤ 1 <;> norm_num [Real.dist_eq]

/-- The concrete expansion has interaction bound one at every rate between zero and one. -/
private noncomputable def effective (ν : ℝ) (hν : 0 ≤ ν) (hν' : ν ≤ 1) :
    EffectiveInteraction marginalLog 1 ν where
  term := interaction
  local_term R X := by
    by_cases hX : X = Finset.univ
    · simp [interaction, hX]
    · simp [interaction, hX]
  expansion R := by
    rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _) (by
      intro X _ hX
      simp [interaction, hX])]
    simp [interaction]
  weighted_bound R x := by
    rw [Finset.sum_eq_single_of_mem Finset.univ (by simp) (by
      intro X _ hX
      simp [interaction, hX])]
    by_cases hR : R = Finset.univ
    · have hprod : ν * Metric.diam (Set.univ : Set (Fin 2)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left diameter_le hν).trans (by simpa using hν')
      simpa [interaction, marginalLog, hR, norm_coupling, ← Real.exp_add] using
        (Real.exp_le_exp.mpr (show -1 + ν * Metric.diam (Set.univ : Set (Fin 2)) ≤ 0 by linarith))
    · simp [interaction, marginalLog, hR]

/-- The distance between the two singleton regions in the decay test is exactly one. -/
private theorem separated :
    setDistOf dist ({0} : Finset (Fin 2)) {1} = 1 := by
  unfold setDistOf
  simp only [Finset.mem_singleton, exists_eq_left, Set.ofPred_eq_eq_singleton, csInf_singleton]
  change dist (_ : ℝ) _ = 1
  norm_num [Real.dist_eq]

/-- The four-log difference is the nonzero coupling for the two singleton regions. -/
private theorem four_log_eq :
    conditionalLogOperator marginalLog {0} {1} ∅ = coupling := by
  have hfull : ({0} ∪ {1} : Finset (Fin 2)) = Finset.univ := by decide
  have hzero : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hone : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hempty : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  simp [conditionalLogOperator, marginalLog, hfull, hzero, hone, hempty]

/-- The direct decay estimate bounds a strictly positive spectral norm. -/
example : 0 < ‖conditionalLogOperator marginalLog {0} {1} ∅‖ ∧
    ‖conditionalLogOperator marginalLog {0} {1} ∅‖ ≤ 4 * Real.exp (-1) := by
  constructor
  · rw [four_log_eq, norm_coupling]
    exact Real.exp_pos _
  · simpa [separated] using
      conditional_log_decay marginalLog (by norm_num) (effective 1 (by norm_num) le_rfl) {0} {1} ∅

/-- The uniform constants control the nonzero four-log operator at distance one. -/
example : ∃ K ξ : ℝ, 0 < K ∧ 0 < ξ ∧ ‖coupling‖ ≤ K * 2 * Real.exp (-1 / ξ) := by
  obtain ⟨K, ξ, hK, hξ, h⟩ :=
    uniform_conditional_log_decay marginalLog (by norm_num)
      (effective 1 (by norm_num) le_rfl)
  exact ⟨K, ξ, hK, hξ, by simpa [four_log_eq, separated] using h {0} {1} ∅⟩

/-- The limiting-rate estimate applies to the same nonzero coupling at rate one. -/
example : ‖coupling‖ ≤ 4 * Real.exp (-1) := by
  simpa [four_log_eq, separated] using
    conditional_log_decay_at_limit marginalLog (μ := 1) (by norm_num)
      (fun ν hν hν' => ⟨effective ν hν hν'.le⟩) {0} {1} ∅

#print axioms conditional_log_decay
#print axioms uniform_conditional_log_decay
#print axioms conditional_log_decay_at_limit

end QatlibTests.GibbsSamplingEffectiveDecay
