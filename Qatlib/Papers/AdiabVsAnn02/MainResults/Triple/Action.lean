/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Wells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict positivity of the paper's actual instanton action

This result concerns Eqs. (26a) and (26b) at the proved transition.
Identifying the finite spectral exponent with this integral is a separate
asymptotic problem.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

variable {θ φ α : ℝ}

/-- The sine never vanishes anywhere on the closed barrier interval. -/
theorem Wells.sin_pos (h : Wells q s θ φ) (ha : α ∈ Set.Icc θ φ) :
    0 < sin α := by
  have h₁ := AngleBest.inner_angle h.1 h.2.2.2.1
  have h₂ := AngleBest.inner_angle h.1 h.2.2.2.2
  exact sin_pos_of_pos_of_lt_pi (h₁.1.trans_le ha.1) (ha.2.trans_lt h₂.2)

/-- The argument of arcosh belongs to its physical domain, including
both endpoints where it is one. -/
theorem Wells.phase_range (h : Wells q s θ φ) (ha : α ∈ Set.Icc θ φ) :
    1 ≤ 1+(effectivePotential q α s-effectivePotential q θ s)/(2*(1-s)*sin α) := by
  have hθ := h.2.2.2.1
  have hφ := h.2.2.2.2
  have ha' : α ∈ Set.Icc (0:ℝ) π :=
    ⟨hθ.1.1.trans ha.1,ha.2.trans hφ.1.2⟩
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hθ.2 α ha'))
    (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h.1.2)) (h.sin_pos ha)).le)

/-- The integrand in Eq. (26a) is continuous, including at the
two minimizing endpoints. -/
theorem Wells.continuous (h : Wells q s θ φ) :
    ContinuousOn (fun α => instantonPhase q s θ α*sin α) (Set.Icc θ φ) := by
  unfold instantonPhase
  apply ContinuousOn.mul _ continuous_sin.continuousOn
  refine continuousOn_arcosh.comp (continuousOn_const.add (ContinuousOn.div ?_ ?_ ?_))
    (fun _ hu => h.phase_range hu)
  · unfold effectivePotential gSym
    fun_prop
  · fun_prop
  · exact fun _ hu => (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h.1.2)) (h.sin_pos hu)).ne'

/-- Every strictly interior instanton phase is positive. -/
theorem Wells.phase_pos (h : Wells q s θ φ) (ha : α ∈ Set.Ioo θ φ) :
    0 < instantonPhase q s θ α :=
  instantonPhase_pos q _ _ _ h.1.2 (h.sin_pos (Set.Ioo_subset_Icc_self ha)) (sub_pos.mpr (h.barrier ha))

/-- The action is positive with no extra barrier or regularity
hypothesis supplied by the caller. -/
theorem Wells.action_pos (h : Wells q s θ φ) : 0 < instantonAction q s θ φ := by
  have h₁ := h.2.1
  have h₂ := h.2.2.1
  unfold instantonAction
  refine mul_pos (by norm_num) (intervalIntegral.integral_pos (h₁.trans h₂) h.continuous ?_ ?_)
  · intro α ha
    have ha' : α ∈ Set.Icc θ φ := ⟨ha.1.le,ha.2⟩
    exact mul_nonneg (arcosh_nonneg (h.phase_range ha')) (h.sin_pos ha').le
  · exact ⟨π/2,⟨h₁.le,h₂.le⟩,mul_pos (h.phase_pos ⟨h₁,h₂⟩) (by rw [sin_pi_div_two]; norm_num)⟩

/-- For every admissible integer penalty the two minima and their
positive action exist at the unique transition. -/
theorem action (hq : 3 ≤ q) :
    ∃ s θ φ, Wells q s θ φ ∧ 0 < instantonAction q s θ φ := by
  obtain ⟨s,θ,φ,h⟩ := (polar_transition hq).exists
  exact ⟨s,θ,φ,h,h.action_pos⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
