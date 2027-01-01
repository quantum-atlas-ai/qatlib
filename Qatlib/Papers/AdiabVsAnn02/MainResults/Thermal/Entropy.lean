/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.LogFloor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two quadratic bounds for the binary entropy term

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- A coefficient controlling the Bregman remainder at an interior point. -/
def curvature (x t : ℝ) :=
  3/(2*(x+2*t))+3/(2*((1-x)+2*(1-t)))

/-- Entropy tangent with an explicit quadratic remainder on the entire
closed interval. -/
theorem entropy_bound (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    entropyTerm t+(log t-log (1-t))*(x-t)+curvature x t*(x-t)^2 ≤
      entropyTerm x := by
  have hf := log_remainder hx.1 ht.1
  have hg := log_remainder (sub_nonneg.mpr hx.2) (sub_pos.mpr ht.2)
  rw [show (1-x)-(1-t)= -(x-t) by ring,neg_sq] at hg
  unfold entropyTerm curvature
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
  linarith only [hf,hg]

/-- The quadratic coefficient is at least two without any restriction
on the position of the center. -/
theorem curvature_ge (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    2 ≤ curvature x t := by
  have hu : 0 < x+2*t := by linarith only [hx.1,ht.1]
  have hv : 0 < (1-x)+2*(1-t) := by linarith only [hx.2,ht.2]
  rw [curvature]
  field_simp
  nlinarith only [sq_nonneg (2*x+4*t-3)]

/-- On the left portion containing all possible small-weight minima
the entropy pays a much larger quadratic cost. -/
theorem curvature_left (hx : x ∈ Set.Icc (0:ℝ) 0.18)
    (ht : t ∈ Set.Icc (0.027:ℝ) 0.028) : 6.85 ≤ curvature x t := by
  have hu : 6.35 ≤ 3/(2*(x+2*t)) := by
    rw [le_div_iff₀ (by linarith only [ht.1,hx.1])]
    linarith only [hx.2,ht.2]
  have hv : 0.5 ≤ 3/(2*((1-x)+2*(1-t))) := by
    rw [le_div_iff₀ (by linarith only [ht.2,hx.2])]
    linarith only [hx.1,ht.1]
  unfold curvature
  linarith only [hu,hv]

/-- The entropy is unchanged under the exchange of zeros and ones. -/
theorem entropy_symm (x : ℝ) : entropyTerm (1-x) = entropyTerm x := by
  rw [entropyTerm,entropyTerm,sub_sub_cancel,add_comm]

/-- Continuity includes the two pure weights. -/
theorem entropy_continuous : Continuous entropyTerm :=
  (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).add
    Real.continuous_mul_log

/-- The entropy term decreases strictly up to half the bits. -/
theorem entropy_decreasing : StrictAntiOn entropyTerm (Set.Icc (0:ℝ) (1/2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) entropy_continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hu : x < 1-x := by linarith only [hx.2]
  rw [(hasDerivAt_entropyTerm x hx.1.ne' (by linarith only [hx.2])).deriv]
  exact sub_neg.mpr (Real.log_lt_log hx.1 hu)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
