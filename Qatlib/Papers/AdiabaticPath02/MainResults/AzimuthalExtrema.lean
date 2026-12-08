/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AdiabaticPath02.MainResults.EffectivePotential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Azimuthal reduction for the modified effective potential

[FarhiGoldstoneGutmann2002a], §3, Eqs. (26)–(30), plots the two meridians at azimuth
zero and π. They capture the minimum and maximum values on every latitude, including
flat latitudes. At the terminal schedule point the global maximum also occurs away
from either plotted meridian, at a nonpolar latitude. These facts concern the classical
effective potential; quantum tracking requires a separate argument.
-/

public section

namespace Qatlib.Papers.AdiabaticPath02.MainResults

open Qatlib.Papers.AdiabaticPath02.MainResults.PathDefs
open Qatlib.Papers.AdiabaticPath02.MainResults.EffectivePotential

/-- At arbitrary polar angle and schedule parameter, the azimuthal potential lies between
the values on the two plotted meridians, both of which are attained. -/
theorem potential_between_meridians (θ φ s : ℝ) :
    min (V θ 0 s) (V θ Real.pi s) ≤ V θ φ s ∧
      V θ φ s ≤ max (V θ 0 s) (V θ Real.pi s) := by
  simp only [V_phi_linear, Real.cos_zero, Real.cos_pi]
  set B := 2 * (1 - s) * Real.sin θ + 8 * s * (1 - s) * Real.cos θ * Real.sin θ
  rcases le_total 0 B with h | h
  · constructor
    · apply min_le_iff.mpr <| Or.inl ?_
      nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one φ) h]
    · apply le_max_iff.mpr <| Or.inr ?_
      nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) h]
  · constructor
    · apply min_le_iff.mpr <| Or.inr ?_
      nlinarith [mul_le_mul_of_nonpos_left (Real.neg_one_le_cos φ) h]
    · apply le_max_iff.mpr <| Or.inl ?_
      nlinarith [mul_le_mul_of_nonpos_left (Real.cos_le_one φ) h]

/-- At s = 1 the latitude with cosine 1/7 maximizes the full potential for every azimuth.
In particular π/2 is a maximizing azimuth at a nonpolar point. -/
theorem terminal_max_at_any_azimuth (φ θ φ' : ℝ) :
    V θ φ' 1 ≤ V (Real.arccos (1/7)) φ 1 := by
  rw [V_one, V_one, V0_one, V0_one, Real.cos_arccos (by norm_num) (by norm_num)]
  have hpos : 0 ≤ 7 * Real.cos θ + 11 := by linarith [Real.neg_one_le_cos θ]
  nlinarith [mul_nonneg (sq_nonneg (Real.cos θ - 1 / 7)) hpos]

end Qatlib.Papers.AdiabaticPath02.MainResults
