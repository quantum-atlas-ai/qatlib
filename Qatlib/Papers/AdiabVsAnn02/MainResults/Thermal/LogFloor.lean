/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A global rational lower bound for the logarithmic remainder

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- Surplus over a rational approximation with fourth-order contact. -/
def logSurplus (x : ℝ) := log x-(x-1)*(5*x+1)/(2*x*(x+2))

/-- The derivative has the sign of x−1. -/
theorem logSurplus_deriv (hx : 0 < x) :
    HasDerivAt logSurplus ((x-1)^3/(x^2*(x+2)^2)) x := by
  have hu := hasDerivAt_id' x
  have ha := (hu.sub_const 1).mul ((hu.const_mul 5).add_const 1)
  have hb := (hu.const_mul 2).mul (hu.add_const 2)
  have hh := (Real.hasDerivAt_log hx.ne').sub (ha.div hb (by dsimp;positivity))
  convert hh using 1
  · rfl
  dsimp
  field_simp
  ring

/-- Clearing the rational logarithmic remainder globally preserves a
one-sided bound, even at ratios smaller than one. -/
theorem log_floor (hx : 0 < x) : (x-1)*(5*x+1)/(2*x*(x+2)) ≤ log x := by
  have hi : logSurplus 1 = 0 := by simp [logSurplus]
  suffices logSurplus 1 ≤ logSurplus x by
    rwa [hi,logSurplus,sub_nonneg] at this
  rcases le_total x 1 with hu|hu
  · have hp (t : ℝ) (ht : t ∈ Set.Icc x 1) := logSurplus_deriv (hx.trans_le ht.1)
    have hh : AntitoneOn logSurplus (Set.Icc x 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t ht => (hp t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hp t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have hv : t ∈ Set.Icc x 1 := interior_subset ht
      have h₀ := hx.trans_le hv.1
      rw [(hp t hv).deriv,pow_succ]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hv.2)) (by positivity)
    exact hh ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu
  have hp (t : ℝ) (ht : t ∈ Set.Icc 1 x) := logSurplus_deriv (zero_lt_one.trans_le ht.1)
  have hh : MonotoneOn logSurplus (Set.Icc 1 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hp t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hp t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hv : t ∈ Set.Icc 1 x := interior_subset ht
    rw [(hp t hv).deriv]
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hv.1) _)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact hh ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu

/-- A one-sided second-order bound for x log x, with its continuous
value at the left endpoint included. -/
theorem log_remainder (hx : 0 ≤ x) (ht : 0 < t) :
    3*(x-t)^2/(2*(x+2*t)) ≤ x*log x-t*log t-(1+log t)*(x-t) := by
  rcases hx.eq_or_lt with he|he
  · subst x
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg t]
  have hh := mul_le_mul_of_nonneg_left (log_floor (div_pos he ht)) hx
  rw [log_div he.ne' ht.ne'] at hh
  have heq : x*((x/t-1)*(5*(x/t)+1)/(2*(x/t)*(x/t+2))) =
      (x-t)+3*(x-t)^2/(2*(x+2*t)) := by
    field_simp
    ring
  linarith only [hh,heq]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
