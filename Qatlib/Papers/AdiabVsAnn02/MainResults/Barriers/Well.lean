/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Ground
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Excited
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Locating the deeper minimum and comparing the two scalar levels

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- The coefficient left after taking a square centered at t. -/
def residualAt (a t : ℝ) := a+2*fourthPower*t^2

/-- A positive stationary point of the tilted quartic. -/
def Well (a t : ℝ) : Prop := 0 < t ∧ 2*t*residualAt a t = bias

/-- A positive solution exists for every real value of the quadratic
coefficient, including throughout the double-well regime. -/
theorem well_exists (a : ℝ) : ∃ t, Well a t := by
  let b := 1+|a|
  have hb : 1 ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have ha : 1 ≤ residualAt a b := by
    have hx : 1-a ≤ b := by dsimp [b];linarith [neg_le_abs a]
    unfold residualAt
    nlinarith only [hb,hx,mul_le_mul_of_nonneg_right rates.2.2.1 (sq_nonneg b)]
  have hc : Continuous (fun x : ℝ => 2*x*residualAt a x) := by
    unfold residualAt
    fun_prop
  have he : bias ∈ Set.Icc (2*0*residualAt a 0) (2*b*residualAt a b) := by
    constructor
    · simpa using (show 0 ≤ bias by linarith only [rates.2.2.2.2.1])
    nlinarith only [ha,hb,rates.2.2.2.2.2]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (show 0 ≤ b by linarith) hc.continuousOn he
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,ht'⟩
  rintro rfl
  simp only [mul_zero,zero_mul] at ht'
  linarith only [ht',rates.2.2.2.2.1]

/-- The remaining quadratic term is strictly positive in the deeper well. -/
theorem Well.positive (h : Well a t) : 0 < residualAt a t := by
  have ht := h.1
  exact pos_of_mul_pos_right (h.2.symm ▸
    (show 0 < bias by linarith only [rates.2.2.2.2.1])) (by positivity)

/-- Exact factorization with a quadratic lower bound near the deeper
well and a separate term lifting the opposite well. -/
theorem Well.factor (h : Well a t) (x : ℝ) :
    quartic a x-quartic a t =
      (fourthPower*(x+t)^2+residualAt a t)*(x-t)^2 := by
  unfold quartic
  rw [← h.2]
  unfold residualAt
  ring

/-- It suffices to control the coefficient on a fixed short interval
to obtain the upper test. -/
theorem Well.localBound (h : Well a t)
    (hu : ∀ x, |x-t| ≤ 0.5 → fourthPower*(x+t)^2+residualAt a t ≤ 1.6*r^2) :
    LocalBound a t r := by
  intro x hx
  rw [h.factor]
  exact mul_le_mul_of_nonneg_right (hu x hx) (sq_nonneg _)

/-- The lower test on all cells and the upper test near the positive
stationary point give a numerical bound independent of the coefficient. -/
theorem outer_gap (hr : 6 ≤ r) (ht : Truncated a t (0.39*r) (r^2))
    (hb : LocalBound a t r) : 0.6 ≤ separation a := by
  have hp : 0 < r := by linarith
  have hk : (0.39*r)^2 ≤ 4*r^2*kineticRate := by
    linarith only [mul_le_mul_of_nonneg_left rates.1 (sq_nonneg r),sq_nonneg r]
  have hh := ht.excited (sq_pos_of_pos hp) (by positivity) hk
  have hu := hb.ground hr
  unfold separation
  linarith only [hr,hh,hu]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
