/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Coercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative transfer margins from the change in phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

variable {u v a b c d p m L : ℝ} {n : ℕ}

variable {z : ℝ}

/-- Adding a small positive correction to the phase always gives a
quadratic separation, including at a zero of the unperturbed phase. -/
theorem outward_gain (hp : 0 ≤ p) (hm : 0 ≤ m) (hL : 1 ≤ L)
    (hz : z ≤ L*p) (hd : d^2 ≤ m*(d+z)) :
    d^2 ≤ 2*L*(cosh (p+m)-cosh p) := by
  have h₁ := cosh_growth hp (le_add_of_nonneg_right hm)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hL)
  have h₃ := mul_le_mul_of_nonneg_left hz hm
  have h₄ := mul_le_mul_of_nonneg_right hL (sq_nonneg m)
  linarith only [hd,h₂,h₃,h₄,sq_nonneg (m-d)]

/-- Inside the barrier, keeping distance at least twice the scale
times the common Lipschitz constant leaves a nonnegative reduced phase. -/
theorem inward_gain (hm : 0 ≤ m) (hu : m ≤ 2*d) (hL : 1 ≤ L) (hd : 0 < d)
    (hz : z ≤ L*p) (hs : d^2 ≤ m*(d+z)) (ht : 2*L*d ≤ z) :
    m ≤ p ∧ d^2 ≤ 4*L*(cosh p-cosh (p-m)) := by
  have h₀ := zero_lt_one.trans_le hL
  have hp : 2*d ≤ p := by
    apply le_of_mul_le_mul_left _ h₀
    linarith only [ht,hz]
  have hz' : d ≤ z := by linarith only [ht,mul_le_mul_of_nonneg_right hL hd.le,hd]
  have hmp := hu.trans hp
  have h₁ := cosh_growth (sub_nonneg.mpr hmp) (sub_le_self p hm)
  have h₂ : p*m ≤ 2*(cosh p-cosh (p-m)) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hmp hm]
  refine ⟨hmp,?_⟩
  linarith only [hs,mul_le_mul_of_nonneg_left hz' hm,
    mul_le_mul_of_nonneg_left hz hm,mul_le_mul_of_nonneg_left h₂ h₀.le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
