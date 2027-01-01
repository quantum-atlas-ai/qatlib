/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Rounding, the additive block and the asymptotic regime of Eq. (5)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open SourceTermCount

/-- Exact length after rounding is bounded by ten times the Eq. (5)
shape plus one macro. No assumption B ≥ 1 is needed. -/
theorem cost_rounded {p : ℕ} (hp : 0 < p) {L B y t ε : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B) (hy : 0 ≤ y) (ht : 0 ≤ t) (hε : 0 < ε) :
    sourceNumTerms p L B y t ε ≤ 10*eq5Bound p L B y t ε + sourceMacroCount L p := by
  have hx : 0 ≤ sourceSegmentReal p L B y t ε := by
    unfold sourceSegmentReal
    positivity
  have hm : 0 ≤ sourceMacroCount L p := by unfold sourceMacroCount; positivity
  unfold sourceNumTerms sourceSegments
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx).le hm).trans_eq ?_
  rw [add_mul,one_mul,sourceSegmentReal_mul_macro hp hL hB]

/-- One extra macro can be absorbed when the real expression is
at least one. This condition is distinct from ε ≤ y t. -/
theorem cost_clean {p : ℕ} (hp : 0 < p) {L B y t ε : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B) (hy : 0 ≤ y) (ht : 0 ≤ t) (hε : 0 < ε)
    (hx : 1 ≤ sourceSegmentReal p L B y t ε) :
    sourceNumTerms p L B y t ε ≤ 20*eq5Bound p L B y t ε := by
  have hm : 0 ≤ sourceMacroCount L p := by unfold sourceMacroCount; positivity
  have he := mul_le_mul_of_nonneg_right hx hm
  rw [one_mul,sourceSegmentReal_mul_macro hp hL hB] at he
  exact (cost_rounded hp hL hB hy ht hε).trans (by linarith)

/-- For fixed nondegenerate parameters this positive threshold ensures
both the source accuracy regime and absorption of the ceiling. -/
def accuracyThreshold (p : ℕ) (L B y t : ℝ) :=
  min (y*t) (((5:ℝ)^(p+1) * L * B * t)^(2*p) * 5^(2*p) * L^2 * (y*t))

/-- The clean asymptotic estimate has a nonzero range of precisions. -/
theorem threshold_pos (p : ℕ) {L B y t : ℝ}
    (hL : 0 < L) (hB : 0 < B) (hy : 0 < y) (ht : 0 < t) :
    0 < accuracyThreshold p L B y t := by
  unfold accuracyThreshold
  positivity

/-- Below the threshold, the real expression in (14) is at least
one for every positive structure scale. -/
theorem threshold_regime {p : ℕ} (hp : 0 < p) {L B y t ε : ℝ}
    (hL : 0 < L) (hB : 0 < B) (hy : 0 < y) (ht : 0 < t) (hε : 0 < ε)
    (h : ε ≤ accuracyThreshold p L B y t) :
    ε ≤ y*t ∧ 1 ≤ sourceSegmentReal p L B y t ε := by
  obtain ⟨h1,h2⟩ := le_min_iff.mp h
  refine ⟨h1,?_⟩
  have he : 1 ≤ (sourceSegmentReal p L B y t ε)^(2*p) := by
    rw [segment_factor p hL hy.le ht hε,mul_pow,balance_power hp hL.le hy.le ht.le hε]
    calc
      _ ≤ (((5:ℝ)^(p+1)*L*B*t)^(2*p)*5^(2*p)*L^2*(y*t))/ε := (one_le_div hε).mpr h2
      _ = _ := by ring
  by_contra! hh
  have hr : 0 ≤ sourceSegmentReal p L B y t ε := by unfold sourceSegmentReal; positivity
  exact (pow_lt_one₀ hr hh (by positivity : 2*p ≠ 0)).not_ge he

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
