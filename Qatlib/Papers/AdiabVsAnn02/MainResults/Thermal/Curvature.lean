/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Interior
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Strict convexity on each portion supporting optimal weights

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- Second derivative in a form that separates the entropic term. -/
def second (a x : ℝ) := 56*x-40+a*(1/x+1/(1-x))

/-- Differentiate the interior slope. -/
theorem second_deriv (hx : x ∈ Set.Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (slope a) (second a x) x := by
  convert hasDerivAt_freeEnergySym_deriv 3 a x hx.1.ne' hx.2.ne using 1
  · funext u
    unfold slope
    ring
  unfold second
  ring

/-- Lower branch curvature is positive throughout the interval spanned
by any pair of candidate stationary points. -/
theorem second_left (hx : x ∈ Set.Ioo (0:ℝ) 1) (ha : 50*x ≤ a) :
    0 < second a x := by
  have hu := hx.1
  have hv := sub_pos.mpr hx.2
  have hp : 0 < a := by linarith
  have hh : 50 ≤ a/x := (le_div_iff₀ hu).mpr ha
  unfold second
  rw [mul_add,mul_one_div]
  linarith only [hh,hu,show 0 < a*(1/(1-x)) by positivity]

/-- Every point to the right has positive curvature once a > 3. -/
theorem second_right (hx : x ∈ Set.Ioo (0:ℝ) 1) (hu : 1/2 ≤ x) (ha : 3 < a) :
    0 < second a x := by
  have hv := hx.1
  have hh := sub_pos.mpr hx.2
  have ht : 4 ≤ 1/x+1/(1-x) := by
    field_simp
    nlinarith only [sq_nonneg (2*x-1)]
  unfold second
  linarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ a),ha,hu]

/-- Two distinct interior positions in a region of strictly positive
curvature cannot both be stationary. -/
theorem ordered_slope (h : x ∈ Set.Ioo (0:ℝ) 1) (k : y ∈ Set.Ioo (0:ℝ) 1)
    (hxy : x < y) (hs : ∀ t ∈ Set.Icc x y, 0 < second a t) : slope a x < slope a y := by
  have hh (t : ℝ) (ht : t ∈ Set.Icc x y) :=
    second_deriv (show t ∈ Set.Ioo (0:ℝ) 1 from ⟨h.1.trans_le ht.1,ht.2.trans_lt k.2⟩) a
  have hu : StrictMonoOn (slope a) (Set.Icc x y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(hh t (interior_subset ht)).deriv]
    exact hs t (interior_subset ht)
  exact hu ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
