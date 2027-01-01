/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TiePotential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A smooth leading cost with one minimum

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Filter Set
open scoped Topology ContDiff
variable {n m k j w : ℕ} {s t x y z : ℝ}

namespace Profiles



/-- A flat well near zero, with a strictly descending slope at half weight. -/
def shape (x : ℝ) := expNegInvGlue (x^2)*exp (-20*x)

/-- No loss of differentiability at the minimum. -/
theorem smooth : ContDiff ℝ ∞ shape := by
  unfold shape
  fun_prop

/-- The left endpoint is the sole zero. -/
theorem root : shape 0 = 0 := by simp [shape]

/-- Positivity is strict at all nonzero coordinates. -/
theorem positive (h : x ≠ 0) : 0 < shape x :=
  mul_pos (expNegInvGlue.pos_of_pos (sq_pos_of_ne_zero h)) (exp_pos _)

/-- In particular the leading profile has no competing minimum on the right. -/
theorem unique : IsMinOn shape (Icc (0:ℝ) 1) 0 ∧
    ∀ x ∈ Icc (0:ℝ) 1, IsMinOn shape (Icc (0:ℝ) 1) x → x = 0 := by
  have h (u : ℝ) (hu : u ≠ 0) : shape 0 < shape u := root.symm ▸ positive hu
  constructor
  · intro u _
    by_cases he : u = 0
    · exact le_of_eq (congrArg shape he.symm)
    exact (h u he).le
  intro u _ hu
  by_contra he
  exact (h u he).not_ge (hu (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))

/-- The closed expression on the positive half-line. -/
theorem formula (h : 0 < x) : shape x = exp (-(x^2)⁻¹ - 20*x) := by
  rw [shape,expNegInvGlue,ite_eq_right (not_le.mpr (by positivity : 0 < x^2)),← exp_add]
  simp only [sub_eq_add_neg,neg_mul]

/-- The derivative required by the weight-profile test is strictly negative. -/
theorem slope : HasDerivAt shape (-4*shape (1/2)) (1/2) := by
  let z : ℝ := 1/2
  have hz : 0 < z := by norm_num [z]
  have hp := hasDerivAt_id' z
  have hq := (((hp.pow 2).inv (by change z^2 ≠ 0;positivity)).neg.sub
    (hp.const_mul 20)).exp
  apply HasDerivAt.congr_of_eventuallyEq (f := fun u : ℝ => exp (-(u^2)⁻¹ - 20*u))
  · rw [formula (show (0:ℝ) < 1/2 by norm_num)]
    convert hq using 1
    norm_num [z]
    ring
  · filter_upwards [lt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)] with u hu
    exact formula hu

/-- An upper estimate valid even on the flat side of the barrier. -/
theorem flat (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) :
    shape x ≤ exp (-(y^2)⁻¹) := by
  have h := expNegInvGlue.monotone (pow_le_pow_left₀ hx hxy 2)
  have he : exp (-20*x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold shape
  refine (mul_le_of_le_one_right (expNegInvGlue.nonneg _) he).trans (h.trans ?_)
  rw [expNegInvGlue,ite_eq_right (not_le.mpr (by positivity : 0 < y^2))]

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
