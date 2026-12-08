/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.EllipticEndpoint
public import Qatlib.Papers.AdversarySrch07.MainResults.EllipticGenerating
public import Qatlib.Papers.AdversarySrch07.MainResults.LandauTail
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# The finite part of the ordered-search generating function

In [ChildsLee2008], Corollary 5, the logarithmic generating function determines
the additive constant. Subtracting the harmonic coefficient first gives a series
with bounded tails. Its Abel limit is the finite part of the complete elliptic
integral at parameter one.
-/

set_option autoImplicit false

open Filter
open scoped BigOperators Topology
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence
open Qatlib.Papers.AdversarySrch07.MainResults.EllipticGenerating
open Qatlib.Papers.AdversarySrch07.MainResults.EllipticEndpoint
open Qatlib.Papers.AdversarySrch07.MainResults.LandauTail

namespace Qatlib.Papers.AdversarySrch07.MainResults.LandauConstant

private theorem squared_series_summable {z : ℝ} (hz : 0 ≤ z) (h1 : z < 1) :
    Summable (fun k : ℕ => xi k ^ 2 * z^k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg hz _))
    (fun k => ?_) (summable_geometric_of_lt_one hz h1)
  have hsq : xi k ^ 2 ≤ 1 := by
    have h := mul_nonneg (xi_pos k).le (sub_nonneg.mpr (xi_le_one k))
    nlinarith [xi_le_one k]
  exact mul_le_of_le_one_left (pow_nonneg hz _) hsq

private theorem harmonic_series_at {z : ℝ} (hz : 0 ≤ z) (h1 : z < 1) :
    HasSum (fun k : ℕ => z^k / (k : ℝ)) (-Real.log (1-z)) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hz).trans_lt h1)
  have shift := (hasSum_nat_add_iff 1 (f := fun k : ℕ => z^k / (k : ℝ))
    (g := -Real.log (1-z))).mp (by simpa using hs)
  simpa using shift

/-- Below the endpoint, subtracting the harmonic coefficients adds precisely
`log (1-z)` to the elliptic integral. -/
theorem regularized_series_eq_elliptic {z : ℝ} (hz : 0 ≤ z) (h1 : z < 1) :
    (∑' k : ℕ, regularizedCoefficient k * z^k) = ellipticIntegral z + Real.log (1-z) := by
  have ht := ((squared_series_summable hz h1).hasSum.mul_left Real.pi).sub (harmonic_series_at hz h1)
  have coeff (k : ℕ) :
      regularizedCoefficient k * z^k = Real.pi * (xi k ^ 2 * z^k) - z^k / (k : ℝ) := by
    unfold regularizedCoefficient
    ring
  simp_rw [coeff]
  rw [ht.tsum_eq, sub_neg_eq_add, xi_sq_tsum_mul_pi_eq_elliptic_integral hz h1]
  rfl

/-- The finite part obtained after removing the harmonic coefficient is `log 16`. -/
theorem finite_part_eq_log_sixteen : finitePart = Real.log 16 := by
  apply tendsto_nhds_unique tendsto_regularized_series
  apply tendsto_elliptic_integral_add_log.congr'
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Iio 1),
    nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with z hz hzpos
  exact (regularized_series_eq_elliptic (le_of_lt hzpos) hz).symm

end Qatlib.Papers.AdversarySrch07.MainResults.LandauConstant
