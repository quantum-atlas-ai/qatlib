/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockLegalGap
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreePrintedPenalty
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeHistoryDistance

@[expose] public section

/-!
# The three-local spectral conclusions at the original penalty

Combining the legal-space gap of [AharonovEtAl2007Adiabatic], Lemma 3.12,
with the perturbation estimates of Lemmas 3.17–3.19 (printed pp. 18–20)
gives explicit inverse-cubic gap and final ground-state accuracy bounds.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Lemma 3.18 at the prescribed penalty, with explicit finite-length hypotheses. -/
theorem source_three_uniform_gap {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε s : ℝ) (hε : 0 < ε) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hwidth : n ≤ 2 * L) (hSize : 200 * ε ^ 2 ≤ (L : ℝ)) :
    GapAtLeast (sourcePathThree n L hL gates ((ε ^ 2)⁻¹ * (L : ℝ) ^ 6) s)
      (1 / (12 * (L : ℝ) ^ 3)) := by
  have hlegal : GapAtLeast (legalPath hL gates s) ((1 / 6 : ℝ) / (L : ℝ) ^ 3) := by
    rw [div_div]
    exact source_legal_gap_cubic hL gates s hs₀ hs₁
  have hsize' : ε ^ 2 * (8 + 32 / (1 / 6 : ℝ)) ≤ (L : ℝ) := by
    norm_num
    simpa only [mul_comm] using hSize
  have h := source_three_printed_penalty_gap hL gates ε (1 / 6) s hε (by norm_num)
    hs₀ hs₁ hwidth hsize' hlegal
  have hcoef : ((1 / 6 : ℝ) / (L : ℝ) ^ 3) / 2 = 1 / (12 * (L : ℝ) ^ 3) := by
    rw [div_div, div_div]
    ring
  rwa [hcoef] at h

/-- Lemma 3.19 at the prescribed penalty, with a concrete threshold for the
phase-adjusted Euclidean error. -/
theorem source_three_final_error {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε : ℝ) (hε : 0 < ε) (hwidth : n ≤ 2 * L)
    (hSize : 16 * ε ^ 2 ≤ (L : ℝ)) (hLarge : 384 ≤ (L : ℝ)) :
    ∃ (χ : Vector (TotalBasis n L)) (z : ℂ),
      IsGroundVector (sourcePathThree n L hL gates ((ε ^ 2)⁻¹ * (L : ℝ) ^ 6) 1) χ ∧
      Complex.normSq z = 1 ∧ l2Dist (historyState gates) (z • χ) ≤ ε := by
  have hlegal : GapAtLeast (legalPath hL gates 1) ((1 / 6 : ℝ) / (L : ℝ) ^ 3) := by
    rw [div_div]
    exact source_legal_gap_cubic hL gates 1 (by norm_num) le_rfl
  exact source_three_history_error hL gates ε (1 / 6) hε (by norm_num) hwidth hSize
    (by linarith only [hLarge]) hlegal

end Qatlib.Papers.AdiabEquiv04.MainResults
