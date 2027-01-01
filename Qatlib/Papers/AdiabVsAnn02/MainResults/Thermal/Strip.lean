/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Drift
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Correction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A shrinking strip where the finite Metropolis direction differs

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- The coexistence point in the larger-weight branch is stationary. -/
theorem stationary_high : slope transition (point true) = 0 := by
  have hl := point_bounds.2.1
  have hu := point_bounds.2.2
  exact (point_spec true).2.2.critical ⟨by linarith,by linarith⟩

/-- Just to the left of that point, the continuum slope is negative
but its absolute value is at most 24 times the distance. -/
theorem slope_near (hx : 1/2 < x) (hy : x < point true) :
    -(24*(point true-x)) ≤ slope transition x ∧ slope transition x < 0 := by
  have hu : point true ≤ 0.68 := by linarith only [point_bounds.2.2]
  have ha : 3 < transition := by linarith only [transition_digits.1]
  have hb : transition < 4 := by linarith only [transition_digits.2.1]
  constructor
  · have h₁ := gradient_near hy.le hu
    have h₂ := mul_le_mul_of_nonneg_left (odds_drop hx.le hy.le hu) (by linarith : 0 ≤ transition)
    have h₃ := mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr hy.le)
    have hs := stationary_high
    unfold gradient at h₁
    unfold slope at hs ⊢
    linarith only [h₁,h₂,h₃,hs]
  have he : slope transition x < slope transition (point true) := by
    refine ordered_slope ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ hy ?_
    intro t ht
    exact second_right ⟨by linarith only [hx,ht.1],by linarith only [hu,ht.2]⟩
      (hx.le.trans ht.1) ha
  rwa [stationary_high] at he

/-- At a layer less than 0.04 of a lattice spacing before the larger
minimum, the reverse-edge correction changes the strict comparison. -/
theorem strip (hn : 0 < n) (hi : 0 < i) (hx : 1/2 < fraction n i)
    (hy : fraction n i < point true)
    (hs : (n:ℝ)*(point true-fraction n i) < 0.04) :
    slope transition (fraction n i) < 0 ∧ rightProb transition n i < leftProb transition n i := by
  obtain ⟨hl,hu⟩ := slope_near hx hy
  have ha : 0 < transition := by linarith only [transition_digits.1]
  have hv : fraction n i < 0.68 := by linarith only [hy,point_bounds.2.2]
  refine ⟨hu,shifted_left ha hn hi hx (by linarith) ?_⟩
  have hp : 0 < (n:ℝ) := by positivity
  apply pos_of_mul_pos_right _ hp.le
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_left hl hp.le,hs,hv]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
