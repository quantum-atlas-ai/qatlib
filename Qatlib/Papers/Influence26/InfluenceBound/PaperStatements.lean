/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Main
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.PaperTheorems
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.PaperInequalities

/-!
# The influence and row inequalities in the paper's normalizations

[Turturean2026], Theorems 1.1, 5.4, 6.8, 7.10 and 8.3 and Corollaries 1.2 and 7.11.
The unrestricted sign-cube theorem also covers constant polynomials in a nonempty cube.
The two bounds on Boolean-cube influence hold at the same coordinate.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

/-- A bounded sign-cube function of Fourier degree at most d has a coordinate satisfying
the explicit bound, including at variance zero whenever the dimension and d are positive. -/
theorem signed_cube_influence : Bridge.MainTheoremPrinted :=
  Bridge.mainTheorem_iff_printed.mp mainTheorem

/-- On the variance and degree range of a nonconstant bounded Boolean-cube polynomial,
the explicit influence threshold dominates the seventh-power threshold. -/
theorem seventh_power_le_explicit {v D : ℝ} (hv : 0 < v) (hq : v ≤ 1 / 4) (hd : 1 ≤ D) :
    (v / D) ^ 7 ≤ 8 * Real.sqrt 15 / (125 * Real.pi ^ 4) * v ^ ((5 : ℝ) / 2) / D ^ 6 := by
  rw [Bridge.rpow_five_halves hv.le]
  have hd0 : 0 < D := zero_lt_one.trans_le hd
  let I := 8 * Real.sqrt 15 / (125 * Real.pi ^ 4) * (v ^ 2 * Real.sqrt v) / D ^ 6
  have hI : 0 ≤ I := by dsimp [I]; positivity
  exact Bridge.ratio_pow_le hv hq hd hI
    ((Bridge.sqrt_form_iff (c₁ := 8) (c₂ := 125) (m := 3125) (k := 192)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv.le hd0 hI).mp le_rfl)

/-- The reciprocal row-cost bound uses the maximum Boolean flip probability. -/
theorem two_sided_reciprocal_cost : Bridge.TwoSidedPrinted :=
  Bridge.twoSided_iff_printed.mp twoSidedInequality

/-- Every bounded degree-d sign-cube function admits the stated row at each point. -/
theorem pointwise_degree_row_bound : Bridge.RowBoundPMPrinted :=
  Bridge.rowBoundPM_iff_printed.mp rowBoundPM

/-- The mean-increment estimate follows solely from the stated bounded row costs. -/
theorem mean_increment_of_rows : Bridge.MeanIncrementPrinted :=
  Bridge.meanIncrement_iff_printed.mp meanIncrementBound

/-- The sign-cube influence estimate in terms of the actual total increment and row bound. -/
theorem influence_of_rows : Bridge.InfluencePrinted :=
  Bridge.influence_iff_printed.mp influenceBound

/-- Bounded degree gives the explicit lower bound for the mean absolute increment. -/
theorem mean_increment_of_degree : Bridge.MeanIncrementDegreePrinted :=
  Bridge.meanIncrementDegree_iff_printed.mp meanIncrementDegreeBound

/-- Squaring the degree-dependent mean-increment bound gives the cubic-variance
influence consequence immediately following Corollary 7.11. -/
theorem cubic_variance_degree_influence {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (f : Cube ι → ℝ) (hb : ∀ x, |f x| ≤ 1) (hd : HasDegreeLE f d)
    (hv : 0 < variance f) :
    ∃ j, variance f ^ 3 ≤ 144 * Real.pi ^ 8 * (d : ℝ) ^ 8 * inflR f j := by
  obtain ⟨j, hj⟩ := meanIncrementDegreeBound ι d f hb hd hv
  refine ⟨j, hj.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (Level.meanAbsIncr_sq_le f j)
    (show 0 ≤ 36 * Real.pi ^ 8 * (d : ℝ) ^ 8 by positivity)
  linarith only [h]

end Qatlib.Papers.Influence26.InfluenceBound
