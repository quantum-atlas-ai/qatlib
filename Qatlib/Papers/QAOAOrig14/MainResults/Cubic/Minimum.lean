/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Ratio
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The minimum of Eq. (35)

First maximize over the two allowed angles, then minimize over the
domain of normalized counts. The proof also treats complete components.
It uses no assumption that a particular numerical optimizer is exact.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open Real

/-- Cost angle followed by mixer angle, as in Eq. (33). -/
def angleDomain : Set (ℝ × ℝ) := Set.Icc (0,0) (2*π,π)

/-- The admissible fixed pair belongs to the optimization domain. -/
theorem fixed_angles_mem : (costAngle,mixerAngle) ∈ angleDomain :=
  ⟨⟨angles_allowed.1.1,angles_allowed.2.1⟩,angles_allowed.1.2,angles_allowed.2.2⟩

/-- The objective per vertex on this angle domain. -/
def profile (s t k : ℝ) (a : ℝ × ℝ) := density s t k (edgeValue a.1 a.2)

/-- The normalized maximum of Eq. (33), including complete components. -/
def bestDensity (s t k : ℝ) := sSup (profile s t k '' angleDomain)

/-- The normalized ratio in Eq. (35), with its complete-component correction. -/
def bestRatio (s t k : ℝ) := bestDensity s t k / budget s t k

/-- The normalized maximum is attained for each triple of densities. -/
theorem best_attained (s t k : ℝ) :
    IsGreatest (profile s t k '' angleDomain) (bestDensity s t k) := by
  have he (c : ℕ) : Continuous fun a : ℝ × ℝ => edgeValue a.1 a.2 c := by
    unfold edgeValue
    fun_prop
  have h : Continuous (profile s t k) := by
    unfold profile density
    exact ((continuous_const.mul (he 2)).add (continuous_const.mul (he 1))).add
      (continuous_const.mul (he 0))
  obtain ⟨a,ha,hm⟩ := (isCompact_Icc : IsCompact angleDomain).exists_isMaxOn
    ⟨_,fixed_angles_mem⟩ h.continuousOn
  have hg : IsGreatest (profile s t k '' angleDomain) (profile s t k a) := by
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact hm hb
  rw [bestDensity,hg.csSup_eq]
  exact hg

variable {s t k : ℝ}

/-- The optimum is at least the value of the fixed admissible pair. -/
theorem fixed_le_best (s t k : ℝ) :
    density s t k (edgeValue costAngle mixerAngle) ≤ bestDensity s t k :=
  (best_attained s t k).2 ⟨_,fixed_angles_mem,rfl⟩

/-- The tree has a matching upper bound for every choice of angles. -/
theorem best_at_origin : bestRatio 0 0 0 = guarantee := by
  obtain ⟨a,_,ha⟩ := (best_attained 0 0 0).1
  have hu := tree_bound a.1 a.2
  have hl := fixed_le_best 0 0 0
  rw [fixed_density] at hl
  unfold profile density at ha
  rw [bestRatio,budget,div_eq_iff (by norm_num)]
  linarith only [ha,hu,hl]

/-- The ratio at every feasible point is at least the tree value. -/
theorem guarantee_le_best (h : feasible s t k) : guarantee ≤ bestRatio s t k := by
  rw [bestRatio,le_div_iff₀ (zero_lt_one.trans_le h.budget_ge)]
  exact (fixed_bound s t k h).trans (fixed_le_best s t k)

/-- Equality in the enlarged domain occurs only at the origin. -/
theorem best_eq_iff (h : feasible s t k) :
    bestRatio s t k = guarantee ↔ s = 0 ∧ t = 0 ∧ k = 0 := by
  constructor
  · intro he
    rw [bestRatio,div_eq_iff (zero_lt_one.trans_le h.budget_ge).ne'] at he
    have hu := (density_slack h).trans (fixed_le_best s t k)
    constructor
    · linarith only [hu,he,h.1,h.2.1,h.2.2.1]
    constructor <;> linarith only [hu,he,h.1,h.2.1,h.2.2.1]
  · rintro ⟨rfl,rfl,rfl⟩
    exact best_at_origin

/-- Exact minimum of the two-variable expression in Eq. (35). -/
theorem equation35 :
    IsLeast {r : ℝ | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 4*s + 3*t ≤ 1 ∧ r = bestRatio s t 0}
      guarantee := by
  refine ⟨⟨0,0,le_rfl,le_rfl,by norm_num,best_at_origin.symm⟩,?_⟩
  rintro _ ⟨s,t,hs,ht,h,rfl⟩
  exact guarantee_le_best ⟨hs,ht,le_rfl,by simpa using h⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
