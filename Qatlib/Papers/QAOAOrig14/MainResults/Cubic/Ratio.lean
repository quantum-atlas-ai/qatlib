/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Angles
public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact lower bound for the cubic ratio

At the fixed angles the loss relative to the six-site tree is
one eighteenth per common neighbor. The compulsory cut losses
outweigh it. A cubic identity gives a matching upper bound on
the tree, valid at every pair of angles.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open Real SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

/-- A cubic polynomial with its maximum at 1/√3 on the positive half-line. -/
theorem cubic_bound {a : ℝ} (ha : 0 ≤ a) : a * (1 - a^2) ≤ 2*√3/9 := by
  have ht : 0 ≤ a + 2*√3/3 := by positivity
  have hp := mul_nonneg (sq_nonneg (a - √3/3)) ht
  have hs : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  linear_combination hp - (a/3 - 2*√3/27) * hs

/-- No angles can improve the six-site tree value. -/
theorem tree_bound (γ β : ℝ) : edgeValue γ β 0 ≤ guarantee := by
  have ha : sin (4*β) * sin γ ≤ |sin γ| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
  have hb := cubic_bound (abs_nonneg (sin γ))
  rw [sq_abs,← cos_sq'] at hb
  have hc := (mul_le_mul_of_nonneg_right ha (sq_nonneg (cos γ))).trans hb
  simp only [edgeValue,pow_zero,sub_self,mul_zero,zero_div,sub_zero,guarantee]
  linarith only [hc]

variable {s t k : ℝ}

/-- Per-vertex score at the fixed angles, with all exceptional
components included. -/
theorem fixed_density (s t k : ℝ) :
    density s t k (edgeValue costAngle mixerAngle) =
      3/2 * guarantee - s/3 - t/6 - 2*k/3 := by
  rw [density,fixed_values.1,fixed_values.2.1,fixed_values.2.2]
  ring

/-- The surplus is positive whenever any counted configuration
occurs. The explicit slack makes uniqueness of the worst case immediate. -/
theorem density_slack (h : feasible s t k) :
    guarantee * budget s t k + (s+t+2*k)/3 ≤
      density s t k (edgeValue costAngle mixerAngle) := by
  rw [fixed_density,budget]
  have hg : 0 ≤ guarantee - 2/3 := by linarith only [guarantee_bounds.1]
  have hn : 0 ≤ s+t+2*k := by linarith only [h.1,h.2.1,h.2.2.1]
  linarith only [mul_nonneg hg hn,h.2.1]

/-- Lower bound on the numerator of Eq. (35) at one admissible pair
of angles throughout the enlarged feasible region. -/
theorem fixed_bound (s t k : ℝ) (h : feasible s t k) :
    guarantee * budget s t k ≤ density s t k (edgeValue costAngle mixerAngle) := by
  linarith only [density_slack h,h.1,h.2.1,h.2.2.1]

/-- Comparison with every cut, given the depth-one value of each
individual edge at the fixed angles. -/
theorem fixed_comparison {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 3)
    (F : Sym2 V → ℝ)
    (hf : ∀ e ∈ G.edgeFinset, F e = edgeValue costAngle mixerAngle (commonCount G e))
    (x : V → Bool) : guarantee * cut G.edgeFinset x ≤ ∑ e ∈ G.edgeFinset, F e :=
  transfer hd F _ hf (by linarith only [guarantee_bounds.1]) fixed_bound x

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
