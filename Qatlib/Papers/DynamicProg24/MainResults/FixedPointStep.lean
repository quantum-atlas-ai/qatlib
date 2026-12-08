/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DynamicProg24.MainResults.SourceModel
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.PaperClaims

@[expose] public section

/-!
# Fixed-point search with distance-dependent precision

The exact partial-reflection step in [SonEtAl2024QuantumDP], Lemma 13, sets the
fixed-point precision to the next value of the hyperbolic contraction
profile. This module identifies the success probability of the actual
two-level search word at that precision.
-/

set_option autoImplicit false

namespace Qatlib.Papers.DynamicProg24.MainResults

open Qatlib.Papers.DynamicProg24.MainResults
open Qatlib.Papers.FixedPtSearch14.FixedPoint
open Qatlib.Papers.FixedPtSearch14.FixedPoint.PaperClaims

/-- At initial good mass `1 - d²`, the odd word of length `2 * l + 1`
with precision tuned to `hProfile l d` has failure probability exactly
`(hProfile l d)²`. This is the scalar search step of Lemma 13 for
`0 < d < 1`, independently of the density-matrix-exponentiation error. -/
theorem fixed_point_success_at_distance (l : ℕ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    publicSuccessProb l (hProfile l d) (1 - d ^ 2) = 1 - (hProfile l d) ^ 2 := by
  let L := 2 * l + 1
  let t := (L : ℝ) * Real.arcosh d⁻¹
  have hL : 0 < (L : ℝ) := by dsimp [L]; positivity
  have hinv : 1 < d⁻¹ := by simpa [one_div] using (one_lt_div hd).2 hd1
  have ht : 0 < t := mul_pos hL (Real.arcosh_pos hinv)
  have hq : hProfile l d = (Real.cosh t)⁻¹ := by
    simp [hProfile, sech, arcsech, t, L, Nat.cast_add, Nat.cast_mul]
  have hqpos : 0 < hProfile l d := hq ▸ inv_pos.mpr (Real.cosh_pos _)
  have hq1 : hProfile l d < 1 := by
    rw [hq, inv_lt_one₀ (Real.cosh_pos _)]
    exact Real.one_lt_cosh.mpr ht.ne'
  have hgamma : ylcGamma L (hProfile l d) = d := by
    simp only [ylcGamma, hq, one_div, inv_inv, Real.arcosh_cosh ht.le]
    change (Real.cosh ((L : ℝ) * Real.arcosh d⁻¹ / (L : ℝ)))⁻¹ = d
    rw [mul_comm, mul_div_cancel_right₀ _ hL.ne', Real.cosh_arcosh hinv.le, inv_inv]
  have hroot : Real.sqrt (1 - (1 - d ^ 2)) = d := by
    rw [show 1 - (1 - d ^ 2) = d ^ 2 by ring, Real.sqrt_sq hd.le]
  have hcheb : cheb L 1 = 1 := by simpa using (cheb_one_div_cosh (n := L) 0)
  rw [claim_c001_chebyshev_success.1 l _ _ hqpos hq1 (by nlinarith) (by nlinarith),
    hroot, show 2 * l + 1 = L from rfl, hgamma, div_self hd.ne', hcheb]
  ring

end Qatlib.Papers.DynamicProg24.MainResults
