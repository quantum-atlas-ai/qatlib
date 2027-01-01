/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Aligned coordinate responses and the original sign threshold

The sign is monotone for either tie bit. If every observed derivative
moves its centered value in the same direction, deleting that term
certifies a nonnegative gain. This also controls the masks on which
the available second moments are small.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

open PredicateFour.CSPFamily Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The sign test is monotone including the fallback at zero. -/
theorem monotone (b : Bool) : Monotone (sign b) := by
  intro x y hxy
  unfold sign Centered.choose
  split
  · next hx => rw [ite_eq_left (hx.trans_le hxy)]
  split
  · split
    · norm_num
    split
    · exact le_rfl
    · cases b <;> norm_num
  split
  · cases b <;> norm_num
  split
  · linarith
  · exact le_rfl

/-- The insertion response has the correct sign for every sample. -/
theorem aligned (b : Bool) {u z : ℝ} (h : 0 ≤ u*z) (x : ℝ) :
    0 ≤ u * (sign b (z+x) - sign b x) := by
  rcases mul_nonneg_iff.mp h with ⟨a,c⟩|⟨a,c⟩
  · exact mul_nonneg a (sub_nonneg.mpr (monotone b (le_add_of_nonneg_left c)))
  exact mul_nonneg_of_nonpos_of_nonpos a (sub_nonpos.mpr
    (monotone b (add_le_of_nonpos_left c)))

variable {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
variable (p : Fin m → FinDist P) (u z : Fin m → P → ℝ) (S : Finset (Fin m))
variable (hu : ∀ i, (p i).expect (u i) = 0) (hz : ∀ i, (p i).expect (z i) = 0)
variable (ha : ∀ i t, |u i t| ≤ 1) (hb : ∀ i t, |z i t| ≤ 1)
variable (hc : ∀ i t, 0 ≤ u i t * z i t)
include hu hc

/-- Nonnegative conditional correlation for arbitrary numbers of terms. -/
theorem nonnegative (b : Bool) : 0 ≤ score p u z S (sign b) := by
  rw [pieces]
  refine Finset.sum_nonneg fun i hi => ?_
  rw [difference p u z S i (hu i)]
  refine (Avg.constant (independentSampleLaw p) 0).ge.trans (Avg.mono _ fun ω => ?_)
  rw [rebuild z S hi ω]
  exact aligned b (hc i _) _

include hz ha hb

/-- An affine lower bound suitable for averaging over assignments and
partitions. The coefficient a is a target fraction of H². -/
theorem affine {H a : ℝ} (hs : (S.card:ℝ) ≤ H^2)
    (hp : 0 < a) (ha' : a ≤ 1) (hH : cutoff (a^2) ≤ H) (b : Bool) :
    margin (a^2)*H * (pairing p u z S - a*H^2) ≤ H^2 * score p u z S (sign b) := by
  have hδ := pow_pos hp 2
  have h := (cutoff_pos hδ).trans_le hH
  have hn := mul_pos (margin_pos hδ) h
  by_cases he : a*H^2 ≤ pairing p u z S
  · have hl : a^2 ≤ a := by rw [sq];exact mul_le_of_le_one_right hp.le ha'
    have hr := positive p u z S hu hz ha hb hs hδ (hl.trans ha') hH
      ((mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans he) (pairing_lower p u z S hs ha hp.le he) b
    have hu' := ((sub_le_self (pairing p u z S) (by positivity : 0 ≤ a*H^2)).trans
      (pairing_upper p u z S ha hb)).trans hs
    rw [mul_comm (H^2)]
    exact mul_le_mul hr hu' (sub_nonneg.mpr he) (hn.le.trans hr)
  exact (mul_nonpos_of_nonneg_of_nonpos hn.le (sub_nonpos.mpr (le_of_not_ge he))).trans
    (mul_nonneg (sq_nonneg _) (nonnegative p u z S hu hc b))

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
