/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MeasFlowDet07.MainResults.PlaneLemma

/-!
# Born probabilities of the conjugate rays in the XZ plane

The public plane counterexample uses unnormalised amplitudes. Their normalised
Born probabilities agree for both real measurement outcomes, while their Y-axis
probabilities separate them. See [BrowneEtAl2007], Lemma 4.
-/

public section

namespace Qatlib.Papers.MeasFlowDet07.MainResults

/-- The two conjugate rays give probability one half for each outcome of any real basis. -/
theorem conjugate_xz_born (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) :
    Complex.normSq ((c : ℂ) + d * Complex.I) / 2 = 1 / 2 ∧
    Complex.normSq ((c : ℂ) - d * Complex.I) / 2 = 1 / 2 ∧
    Complex.normSq ((-d : ℝ) + (c : ℂ) * Complex.I) / 2 = 1 / 2 ∧
    Complex.normSq ((-d : ℝ) - (c : ℂ) * Complex.I) / 2 = 1 / 2 := by
  simp [Complex.normSq_apply, pow_two] at h ⊢
  constructor <;> linarith

/-- The plus Y outcome separates the two rays with Born probabilities one and zero. -/
theorem conjugate_y_born :
    Complex.normSq ((1 : ℂ) - Complex.I * Complex.I) / 4 = 1 ∧
    Complex.normSq ((1 : ℂ) + Complex.I * Complex.I) / 4 = 0 := by
  norm_num [Complex.I_mul_I, Complex.normSq_apply]

/-- In the two-vertex graph state, applying logical `XZ` to the second real outcome
matches the first, including both unnormalised output amplitudes. -/
theorem two_vertex_xz_branches (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) :
    ((-((-d - c) / 2), (-d + c) / 2) : ℝ × ℝ) = ((c + d) / 2, (c - d) / 2) ∧
      ((c + d) / 2) ^ 2 + ((c - d) / 2) ^ 2 = 1 / 2 := by
  refine ⟨Prod.ext (by ring) (by ring), ?_⟩
  nlinarith

end Qatlib.Papers.MeasFlowDet07.MainResults
