/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Probability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The high and low weight phases of the finite triple model

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- Below the transition the Gibbs probability of weights at or above
2.8 percent of the sites is exponentially small. -/
theorem below_layers (ha : 0 < a) (hh : a < transition) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      mass a n (Set.Icc 0.028 1) ≤ exp (-(n:ℝ)*r) := by
  refine concentration ha isCompact_Icc (Set.Icc_subset_Icc (by norm_num) le_rfl) ?_
  intro y hy h
  linarith only [hy.1,h.below hh,point_bounds.1.2]

/-- Above the transition the entire low-weight half has exponentially
small mass. -/
theorem above_layers (hh : transition < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      mass a n (Set.Icc 0 (1/2)) ≤ exp (-(n:ℝ)*r) := by
  have ha : 0 < a := by linarith only [transition_digits.1,hh]
  refine concentration ha isCompact_Icc (Set.Icc_subset_Icc le_rfl (by norm_num)) ?_
  intro y hy h
  exact (h.above hh).1.not_ge hy.2

/-- Outside the critical temperature, excluding any open neighborhood
of the unique minimizer costs exponentially little total probability. -/
theorem off_critical (ha : 0 < a) (h : a ≠ transition) (hx : Winner a x)
    (he : 0 < E) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      mass a n (Set.Icc 0 1 ∩ {y | E ≤ |y-x|}) ≤ exp (-(n:ℝ)*r) := by
  have hc : IsClosed {y : ℝ | E ≤ |y-x|} := isClosed_le continuous_const
    (continuous_id.sub continuous_const).abs
  refine concentration ha (isCompact_Icc.inter_right hc) Set.inter_subset_left ?_
  intro y hy hw
  have hu := (unique_winner ha h).unique hw hx
  have hh : E ≤ |y-x| := hy.2
  rw [hu,sub_self,abs_zero] at hh
  exact he.not_ge hh

/-- At the transition the same conclusion holds for the union of
neighborhoods of both minimizers. No equal-mass assertion is needed. -/
theorem at_critical (he : 0 < E) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, mass transition n
      (Set.Icc 0 1 ∩ {y | E ≤ |y-point false| ∧ E ≤ |y-point true|}) ≤
        exp (-(n:ℝ)*r) := by
  have ha : 0 < transition := by linarith only [transition_digits.1]
  have hc (x : ℝ) : IsClosed {y : ℝ | E ≤ |y-x|} := isClosed_le continuous_const
    (continuous_id.sub continuous_const).abs
  have ht := (hc (point false)).inter (hc (point true))
  refine concentration ha (isCompact_Icc.inter_right ht) Set.inter_subset_left ?_
  intro y hy hw
  obtain ⟨hl,hu⟩ : E ≤ |y-point false| ∧ E ≤ |y-point true| := hy.2
  rcases (critical_pair y).mp hw with rfl|rfl
  · rw [sub_self,abs_zero] at hl
    exact he.not_ge hl
  rw [sub_self,abs_zero] at hu
  exact he.not_ge hu

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
