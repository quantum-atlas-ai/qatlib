/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching limiting peaks to the actual wells
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

variable {θ φ : ℝ}

/-- Before the terminal time, a global minimum cannot occur at a boundary weight. -/
theorem internal (hs : s ∈ Set.Ico (0:ℝ) 1) (hu : Best q s u) : u ∈ Set.Ioo (0:ℝ) 1 := by
  rcases hs.1.eq_or_lt with he|he
  · subst s
    rw [initial_best hu]
    norm_num
  exact inner ⟨he,hs.2⟩ hu

/-- At coexistence all weight minimizers come from one of the two stated angles. -/
theorem belongs (h : Wells q s θ φ) (hu : Best q s u) : u = weight θ ∨ u = weight φ := by
  have he : weight (angleOf u) = u := by
    rw [weight,angleOf,cos_arccos (by linarith only [hu.1.2]) (by linarith only [hu.1.1])]
    ring
  rcases h.only hu.angular with hh|hh
  · exact Or.inl (he.symm.trans (congrArg weight hh))
  exact Or.inr (he.symm.trans (congrArg weight hh))

/-- Every ordered pair of distinct scalar minimizers anywhere along the
interpolation recovers the very same two wells. -/
theorem identify (h : Wells q s θ φ) (hq : 3 ≤ q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : Best q t u) (hv : Best q t v) (huv : u < v) :
    t = s ∧ u = weight θ ∧ v = weight φ := by
  have e := (transition hq).unique (switch_of_two hq ht hu hv huv) h.crossing
  subst t
  have h₁ := (locations h).2.2
  rcases belongs h hu with hu'|hu' <;> rcases belongs h hv with hv'|hv'
  all_goals first | exact ⟨rfl,hu',hv'⟩ | linarith only [hu',hv',h₁,huv]

/-- The total action between any ordered pair of minimizing positions
never exceeds the instanton action. -/
theorem primitive_bound (h : Wells q s θ φ) (hq : 3 ≤ q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : Best q t u) (hv : Best q t v) (huv : u ≤ v) :
    primitive q t v-primitive q t u ≤ instantonAction q s θ φ := by
  rcases huv.eq_or_lt with he|he
  · rw [he,sub_self]
    exact h.action_pos.le
  obtain ⟨h₁,h₂,h₃⟩ := identify h hq ht hu hv he
  rw [h₁,h₂,h₃,action_eq h]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
