/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.SourceConsequences
public import Qatlib.Papers.AdversarySrch07.MainResults.OrderedAsymptotics

@[expose] public section

/-!
# Logarithmic asymptotics of the circular adversary supremum

[ChildsLee2008], Corollary 5, gives the logarithmic term and its constant for the
nonnegative adversary method on cyclic ordered-search inputs. The even and odd
closed forms and the elliptic finite part transfer to the actual source supremum.
-/

set_option autoImplicit false

open Filter Asymptotics
open scoped BigOperators ENNReal
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.AdversarySdp
open Qatlib.Papers.AdversarySrch07.MainResults.OrderedAsymptotics

namespace Qatlib.Papers.AdversarySrch07.MainResults

/-- The finite ordinary-real value of the nonnegative adversary supremum on the
source input labels agrees with its attained Toeplitz formula. -/
theorem osp_adv_toReal_eq_explicit {n : ℕ} (hn : 0 < n) :
    (ospAdvNonneg n).toReal = explicitPositiveValue n := by
  rw [osp_adv_nonneg_eq_explicit hn, ENNReal.toReal_ofReal]
  unfold explicitPositiveValue
  split <;> positivity

/-- Above size one the absolute error in the logarithmic expression of Corollary 5
is bounded by an explicit multiple of the reciprocal input size. -/
theorem osp_adv_log_error {n : ℕ} (hn : 2 ≤ n) :
    |(ospAdvNonneg n).toReal - (2 / Real.pi) *
      (Real.log n + Real.eulerMascheroniConstant + Real.log 8)| ≤
        (9 / Real.pi) * (n : ℝ)⁻¹ := by
  rw [osp_adv_toReal_eq_explicit (by omega : 0 < n)]
  exact explicit_positive_value_log_error hn

/-- The remainder in the source nonnegative adversary bound, after subtracting
`(2/π)(log n+γ+log 8)`, is `O(1/n)`. -/
theorem osp_adv_log_is_big_o :
    (fun n : ℕ => (ospAdvNonneg n).toReal -
      (2 / Real.pi) * (Real.log n + Real.eulerMascheroniConstant + Real.log 8)) =O[atTop]
        (fun n : ℕ => (n : ℝ)⁻¹) := by
  apply Asymptotics.IsBigO.of_bound (9 / Real.pi)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n : 0 ≤ (n : ℝ)))]
    using osp_adv_log_error hn

end Qatlib.Papers.AdversarySrch07.MainResults
