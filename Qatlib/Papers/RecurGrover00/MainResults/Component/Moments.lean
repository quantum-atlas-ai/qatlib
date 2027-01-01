/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Component.Projection

@[expose] public section

/-!
# Exact variance decomposition, including zero entries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Component

open Qatlib.Foundations.PureStateMath
open Finset

variable {I : Type} [Fintype I]

/-- Removing the reference component acts linearly under every test vector. -/
theorem residual_overlap (x η a : QState I) :
    overlap x (residual η a) = overlap x a - overlap x η * mean η a := by
  unfold overlap residual
  simp only [mul_sub, sum_sub_distrib, sum_mul, mul_assoc]

/-- The residual is perpendicular to the reference, without any division hypothesis. -/
theorem orthogonal (η a : QState I) : overlap η (residual η a) = 0 := by
  rw [residual_overlap, self, recover, sub_self]

/-- The second moment splits into an invariant residual and the squared
weighted mean. Unreferenced entries remain inside the residual mass. -/
theorem split (η a : QState I) :
    mass a = mass (residual η a) + mass η * ‖mean η a‖^2 := by
  have hh : overlap (residual η a) η = 0 := by rw [← swap, orthogonal, star_zero]
  have hw : overlap a η = (mass η : ℂ) * star (mean η a) := by
    rw [← swap, ← recover, star_mul, Complex.star_def,
      Complex.conj_ofReal, mul_comm]
  have h : (mass (residual η a) : ℂ) = overlap a (residual η a) := by
    have hs : (mass (residual η a) : ℂ) = overlap (residual η a) a := by
      rw [← self,residual_overlap,hh,zero_mul,sub_zero]
    rw [← swap, ← hs, Complex.star_def, Complex.conj_ofReal]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,h,residual_overlap,hw,self,Complex.ofReal_mul,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]
  change _ = _ + (mass η : ℂ) * (star (mean η a) * mean η a)
  ring

/-- A normalized component with probability at most one has a uniformly
bounded scaled mean. This strengthens (A3) and (A4), independently of r. -/
theorem mean_bound (η a : QState I) (ha : mass a ≤ 1) :
    Real.sqrt (mass η) * ‖mean η a‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, Real.sq_sqrt (nonneg η), one_pow]
  rw [split η a] at ha
  exact le_trans (le_add_of_nonneg_left (nonneg _)) ha

end Qatlib.Papers.RecurGrover00.MainResults.Component
