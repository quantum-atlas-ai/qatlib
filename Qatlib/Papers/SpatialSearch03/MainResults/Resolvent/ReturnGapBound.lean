/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A summable second-difference majorant for the variance deficit

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- Integrate the variance comparison after multiplying by X^(2k).
This is the bound needed for lower rounding estimates. -/
theorem varianceMoment_upper (d k : ℕ) [NeZero d] :
    varianceMoment d (k+1) ≤ ((d:ℝ)-1)/4 *
      (returnMoment d k - 2*returnMoment d (k+1) + returnMoment d (k+2)) := by
  have h1 := walkSquare_integrable d k
  have h2 := (walkSquare_integrable d (k+1)).const_mul 2
  have h3 := walkSquare_integrable d (k+2)
  have h4 : Integrable (fun z => walkSquare z^k - 2*walkSquare z^(k+1)) (angular d) :=
    h1.sub h2
  have h5 : Integrable (fun z => walkSquare z^k - 2*walkSquare z^(k+1) + walkSquare z^(k+2))
      (angular d) := h4.add h3
  have hu := integral_mono (weighted_variance_integrable d (k+1))
    (h5.const_mul (((d:ℝ)-1)/4))
  have hm (z : Torus d) : walkSquare z ^ (k+1) * walkVariance z ≤
      ((d:ℝ)-1)/4 * (walkSquare z^k - 2*walkSquare z^(k+1) + walkSquare z^(k+2)) := by
    rw [pow_succ (walkSquare z) k,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (variance_weight z)
      (pow_nonneg (walkSquare_range z).1 k)).trans_eq (by ring)
  have he := hu hm
  rw [integral_const_mul,integral_add h4 h3,integral_sub h1 h2,integral_const_mul] at he
  exact he

/-- The deficit at positive index is at most a linear factor times the
second difference of the return moments. -/
theorem returnGap_upper (d : ℕ) [NeZero d] {k : ℕ} (hk : 0 < k) :
    returnGap d k ≤ ((d:ℝ)-1)/4 * ((2*(k:ℝ)+1) *
      (returnMoment d (k-1) - 2*returnMoment d k + returnMoment d (k+1))) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [returnGap_exact,Nat.succ_sub_one,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (varianceMoment_upper d j) (by positivity)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
