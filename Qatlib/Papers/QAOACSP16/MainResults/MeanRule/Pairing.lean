/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lower and upper bounds for the moments of the two sums

A positive cross moment forces a variance lower bound for the
centered derivative sum. The same independent-coordinate fourth
moment estimate used for direct comparison gives its L¹ norm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {P : Type} [Fintype P] {m : ℕ}
variable (p : Fin m → FinDist P) (u z : Fin m → P → ℝ) (S : Finset (Fin m))
variable {H a δ : ℝ} (hs : (S.card:ℝ) ≤ H^2)

/-- The covariance of two unit-bounded observations cannot exceed
the number of labels. -/
theorem pairing_upper (hu : ∀ i t, |u i t| ≤ 1) (hz : ∀ i t, |z i t| ≤ 1) :
    pairing p u z S ≤ (S.card:ℝ) := by
  have h (i : Fin m) : (p i).expect (fun t => u i t*z i t) ≤ 1 := by
    refine (Avg.mono (p i) (g := fun _ => 1) ?_).trans_eq (Avg.constant _ _)
    intro t
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hz i t)).trans (hu i t)
  exact (Finset.sum_le_sum (s := S) fun i _ => h i).trans_eq (by simp)

include hs

/-- The comparison consumes the square of the covariance floor. -/
theorem pairing_lower (hu : ∀ i t, |u i t| ≤ 1) (ha : 0 ≤ a)
    (hc : a*H^2 ≤ pairing p u z S) : a^2*H^2 ≤ pairing p z z S := by
  have h (i : Fin m) (t : P) : 2*a*(u i t*z i t) ≤ a^2 + z i t*z i t := by
    have hh : u i t ^ 2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hu i t) 2
    linarith only [sq_nonneg (a*u i t - z i t),mul_le_mul_of_nonneg_left hh (sq_nonneg a)]
  have hi (i : Fin m) : 2*a*(p i).expect (fun t => u i t*z i t) ≤
      a^2 + (p i).expect (fun t => z i t*z i t) := by
    have hh := Avg.mono (p i) (h i)
    rw [Avg.mul,Avg.add,Avg.constant] at hh
    exact hh
  have he := Finset.sum_le_sum (s := S) fun i _ => hi i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at he
  unfold pairing at *
  linarith only [he,mul_le_mul_of_nonneg_left hc ha,mul_le_mul_of_nonneg_right hs (sq_nonneg a)]

variable [DecidableEq P]

/-- Lower first absolute moment on the scale H. -/
theorem abs_lower (hz : ∀ i, (p i).expect (z i) = 0) (hb : ∀ i t, |z i t| ≤ 1)
    (hH : 0 < H) (hδ : 0 ≤ δ) (hm : δ*H^2 ≤ pairing p z z S) :
    δ^2/4 * H ≤ test p z S abs := by
  rw [self_pair p z S hz] at hm
  rw [← Real.sqrt_sq hH.le]
  refine absolute _ (subtotal z S) (sq_nonneg _) hδ hm ((second_le p z hz hb S).trans hs) ?_
  exact (fourth p z hz hb S).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) (by norm_num))

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
