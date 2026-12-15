/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfacesDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# Field cutoff for a finite joint measurement law

[JordanLeePreskill2012], Appendix A.4 of the
[fixed preprint](https://arxiv.org/pdf/1111.3633v2), bounds the probability
discarded by a rectangular field cutoff. This finite outcome version uses
the uncentered second moments of the site fields. It allows correlations
in the joint law and keeps outcomes on the cutoff boundary.
-/

@[expose] public section

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Papers.QFieldTheory11

variable {Site Outcome : Type*} [Fintype Site] [Fintype Outcome]

/-- The probability that at least one site lies outside the cutoff interval. -/
noncomputable def fieldDiscardedMass (law : FinDist Outcome)
    (field : Outcome → Site → ℝ) (cutoff : ℝ) : ℝ := by
  classical
  exact ∑ ω, if ∃ j, cutoff < |field ω j| then law.prob ω else 0

/-- The mass of the field configurations retained at every site. -/
noncomputable def fieldRetainedMass (law : FinDist Outcome)
    (field : Outcome → Site → ℝ) (cutoff : ℝ) : ℝ := by
  classical
  exact ∑ ω, if ∃ j, cutoff < |field ω j| then 0 else law.prob ω

/-- The hard cutoff partitions the measurement law, including its boundary atoms. -/
theorem field_retained_add_discarded (law : FinDist Outcome)
    (field : Outcome → Site → ℝ) (cutoff : ℝ) :
    fieldRetainedMass law field cutoff + fieldDiscardedMass law field cutoff = 1 := by
  classical
  rw [fieldRetainedMass, fieldDiscardedMass, ← Finset.sum_add_distrib, ← law.sum_one]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : ∃ j, cutoff < |field ω j| <;> simp [h]

/-- A union bound with raw second moments controls the discarded mass. -/
theorem field_discarded_mass_le (law : FinDist Outcome)
    (field : Outcome → Site → ℝ) {cutoff : ℝ} (hc : 0 < cutoff) :
    fieldDiscardedMass law field cutoff ≤
      (∑ j, law.expect (fun ω => (field ω j) ^ 2)) / cutoff ^ 2 := by
  classical
  have hc2 : 0 < cutoff ^ 2 := sq_pos_of_pos hc
  unfold fieldDiscardedMass FinDist.expect
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : ∃ j, cutoff < |field ω j|
  · simp only [h, ite_true]
    obtain ⟨j, hj⟩ := h
    have hs : cutoff ^ 2 ≤ (field ω j) ^ 2 := by
      rw [← sq_abs (field ω j)]
      exact pow_le_pow_left₀ hc.le hj.le 2
    have hterm : law.prob ω ≤ law.prob ω * (field ω j) ^ 2 * (cutoff ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hc2]
      exact mul_le_mul_of_nonneg_left hs (law.nonneg ω)
    exact hterm.trans (Finset.single_le_sum
      (fun s _ => mul_nonneg (mul_nonneg (law.nonneg ω) (sq_nonneg _)) (inv_nonneg.mpr hc2.le))
      (Finset.mem_univ j))
  · simp only [h, ite_false]
    exact Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (law.nonneg ω) (sq_nonneg _)) (inv_nonneg.mpr hc2.le))

/-- A supplied bound on the total local second moment gives a retained mass of at least
`1 - error` when the cutoff squared pays for that moment. -/
theorem field_retained_mass_ge (law : FinDist Outcome)
    (field : Outcome → Site → ℝ) {cutoff error : ℝ} (hc : 0 < cutoff)
    (hm : (∑ j, law.expect (fun ω => (field ω j) ^ 2)) ≤ error * cutoff ^ 2) :
    1 - error ≤ fieldRetainedMass law field cutoff := by
  have h := (field_discarded_mass_le law field hc).trans
    ((div_le_iff₀ (sq_pos_of_pos hc)).mpr hm)
  linarith [field_retained_add_discarded law field cutoff]

end Qatlib.Papers.QFieldTheory11
