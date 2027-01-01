/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Padding
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Placement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Error certificates for a fixed-angle readout

An external evaluation need only enclose the real and imaginary
components of the final center row. The error bound and the conversion
of a concrete eleven-entry enclosure to the threshold in Fig. 3 are
exact. The hypothesis on the center row is explicit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Padding

open Definitions Message

variable {p : ℕ}

/-- The real readout using the two components of each center row entry. -/
def estimate (γ x y : Fin p → ℝ) := ∑ i, -2 * γ i * (x i * y i)

/-- Equation (3.11) in real coordinates, with the reflected half
already accounted for. -/
theorem estimate_eq (β γ : Fin p → ℝ) :
    (nuPInf β γ).re = estimate γ (fun i => (center β γ i).re) (fun i => (center β γ i).im) := by
  rw [← placement_value, readColumn, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [sq, Complex.mul_re, Complex.mul_im, Complex.star_def]
  ring

private theorem product_error {x y a b ε : ℝ}
    (hε : ε ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hx : |x-a| ≤ ε) (hy : |y-b| ≤ ε) : |x*y-a*b| ≤ 3*ε := by
  have ht : |y| ≤ 2 := by
    have := abs_add_le (y-b) b
    rw [sub_add_cancel] at this
    linarith
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hx' := mul_le_mul hx ht (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hy' := mul_le_mul ha hy (abs_nonneg _) zero_le_one
  linarith only [hx',hy']

/-- Uniform component errors of at most ε in a bounded approximate
row change the coefficient by at most 6pε for angles of size at most one. -/
theorem readout_error (β γ x y : Fin p → ℝ) {ε : ℝ} (hε : ε ≤ 1)
    (hb : ∀ i, |γ i| ≤ 1 ∧ |x i| ≤ 1 ∧ |y i| ≤ 1)
    (he : ∀ i, |(center β γ i).re - x i| ≤ ε ∧ |(center β γ i).im - y i| ≤ ε) :
    |(nuPInf β γ).re - estimate γ x y| ≤ p * (6*ε) := by
  rw [estimate_eq,estimate,estimate,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin p, (6*ε)) ?_ (by simp)
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hg,hx,hy⟩ := hb i
  have hp := product_error hε hx hy (he i).1 (he i).2
  rw [← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ 2 by norm_num))
    hp (abs_nonneg _) (by norm_num)
  linarith only [hm]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Padding
