/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Chain
import Mathlib.Tactic

/-!
# Conditional consequences for the exponents

[Turturean2026], §9.5. The suggested general variance-squared inequality for real responses
is a premise. The proved degree-to-row bound then yields degree exponent four with its
explicit coefficient.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.Sharpness
open scoped BigOperators

/-- The proposed dimension-independent row inequality for nonconstant real responses. -/
def RealRowVarianceLaw (c : ℝ) : Prop :=
  ∀ (n : ℕ) (K : ℝ), 0 < K → ∀ f : InfluenceBound.Cube (Fin n) → ℝ,
    0 < InfluenceBound.variance f →
    (∃ a : InfluenceBound.Cube (Fin n) → Fin n → ℝ, (∀ x i, 0 ≤ a x i) ∧
      (∀ x, ∑ i, a x i ≤ K) ∧
      ∀ x y, |f x - f y| ≤ ∑ i ∈ InfluenceBound.diffSet x y, a x i) →
    ∃ j, c * InfluenceBound.variance f ^ 2 / K^2 ≤ InfluenceBound.inflR f j

/-- The proposed law would give a degree-four denominator, with coefficient c/π⁴. -/
theorem variance_squared_degree_four_of_row_law {c : ℝ} (hc : 0 < c)
    (hlaw : RealRowVarianceLaw c) {n d : ℕ} (hd : 0 < d)
    (f : InfluenceBound.Cube (Fin n) → ℝ) (hv : 0 < InfluenceBound.variance f)
    (hbound : ∀ x, |f x| ≤ 1) (hdeg : InfluenceBound.HasDegreeLE f d) :
    0 < c / Real.pi^4 ∧ ∃ j,
      (c / Real.pi^4) * InfluenceBound.variance f^2 / (d:ℝ)^4 ≤ InfluenceBound.inflR f j := by
  refine ⟨div_pos hc (pow_pos Real.pi_pos _), ?_⟩
  obtain ⟨j, hj⟩ := hlaw n (Real.pi^2*(d:ℝ)^2) (by positivity) f hv
    (InfluenceBound.rowBoundPM (Fin n) d f hbound hdeg)
  refine ⟨j, ?_⟩
  calc
    _ = c * InfluenceBound.variance f ^ 2 / (Real.pi^2 * (d:ℝ)^2)^2 := by
      have hdn : (d : ℝ) ≠ 0 := by positivity
      field_simp [hdn, Real.pi_ne_zero]
    _ ≤ _ := hj

end Qatlib.Papers.Influence26.Sharpness
