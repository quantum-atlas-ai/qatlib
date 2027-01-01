/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikePoincare
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainPositive
public import Qatlib.Papers.AdiabVsAnn02.MainResults.GapComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact scale and bias for a transverse field

Section 5 fixes the spike cost. The field strength is kept explicit
so the proof applies both to the unit driver and to the earlier
shared-driver convention.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Real Set
variable {d s : ℝ}

/-- Length of the one-bit field of the unperturbed linear cost. -/
def scale (d s : ℝ) := √(((1-s)*d)^2+s^2)

/-- Probability of a one in the linear ground state. -/
def bias (d s : ℝ) := (scale d s-s)/(2*scale d s)

/-- Energy of the linear comparison ground state. -/
def offset (n : ℕ) (d s : ℝ) := (n:ℝ)*((1-s)*d/2-scale d s*bias d s)

/-- Exact square of the one-site scale. -/
theorem scale_sq (d s : ℝ) : scale d s^2 = ((1-s)*d)^2+s^2 :=
  sq_sqrt (by positivity)

/-- Before the final endpoint the transverse term is strictly positive. -/
theorem scale_gt (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) : s < scale d s := by
  have ha := mul_pos (sub_pos.mpr hs.2) hd
  have hh : s^2 < scale d s^2 := by rw [scale_sq]; linarith [sq_pos_of_pos ha]
  exact lt_of_pow_lt_pow_left₀ 2 (by unfold scale; positivity) hh

/-- Positive field implies positive single-bit scale. -/
theorem scale_pos (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) : 0 < scale d s :=
  hs.1.trans_lt (scale_gt hd hs)

/-- For unit field the single-bit scale is bounded away from zero. -/
theorem unit_lower (s : ℝ) : 1/2 ≤ scale 1 s := by
  apply le_of_sq_le_sq _ (by unfold scale; positivity)
  rw [scale_sq]
  nlinarith [sq_nonneg (2*s-1)]

/-- The comparison bias is positive and at most one half. -/
theorem bias_bounds (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) :
    bias d s ∈ Ioc (0:ℝ) (1/2) := by
  have hp := scale_pos hd hs
  refine ⟨div_pos (sub_pos.mpr (scale_gt hd hs)) (by positivity),?_⟩
  rw [bias,div_le_iff₀ (by positivity)]
  linarith [hs.1]

/-- Strictly interior binomial parameters before the endpoint. -/
theorem interior (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) :
    bias d s ∈ Ioo (0:ℝ) 1 :=
  ⟨(bias_bounds hd hs).1,(bias_bounds hd hs).2.trans_lt (by norm_num)⟩

/-- The drift of the conjugated chain recovers the linear cost. -/
theorem drift (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) :
    scale d s*(1-2*bias d s) = s := by
  have hp := scale_pos hd hs
  unfold bias
  field_simp
  ring

/-- The product of the two transition coefficients equals the
squared off-diagonal coefficient of the physical driver. -/
theorem hopping (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) :
    ((1-s)*d/2)^2 = scale d s^2 * bias d s * (1-bias d s) := by
  have hp := scale_pos hd hs
  unfold bias
  field_simp
  linarith only [scale_sq d s]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
