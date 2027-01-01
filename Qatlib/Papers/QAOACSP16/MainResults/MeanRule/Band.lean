/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An interval probability bound with a discrete input law

A hit for the full sum forces a hit in a wider interval after any
deletions of a single bounded coordinate. On that wider interval
the truncated linear test sees the full square of the deleted term.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
variable (p : Fin m → FinDist P) (z : Fin m → P → ℝ) (S : Finset (Fin m))
variable (hz : ∀ i, (p i).expect (z i) = 0) (hb : ∀ i t, |z i t| ≤ 1)
include hz hb

/-- A one-coordinate lower bound on the piece tested by the clipped sum. -/
theorem band_piece (T : ℝ) {i : Fin m} (hi : i ∈ S) :
    (p i).expect (fun t => z i t * z i t) * test p z S (band T) ≤
      piece p z z S (clip T) i := by
  have hn : 0 ≤ (p i).expect (fun t => z i t*z i t) :=
    (Avg.constant (p i) 0).ge.trans (Avg.mono _ fun _ => mul_self_nonneg _)
  have hs : test p z S (band T) ≤ test p z (S.erase i) (band (T+1)) := by
    refine Avg.mono _ fun ω => ?_
    rw [rebuild z S hi ω]
    exact inside _ _ (hb i _)
  refine (mul_le_mul_of_nonneg_left hs hn).trans ?_
  rw [← fresh p z S i (fun t => z i t*z i t) (band (T+1)),difference p z z S i (hz i)]
  refine Avg.mono _ fun ω => ?_
  rw [rebuild z S hi ω,← sq]
  exact crossing _ _ (hb i _)

/-- The variance times the interval mass is controlled by the tested score. -/
theorem band_score (T : ℝ) :
    pairing p z z S * test p z S (band T) ≤ score p z z S (clip T) := by
  rw [pairing,Finset.sum_mul,pieces]
  exact Finset.sum_le_sum fun i hi => band_piece p z S hz hb T hi

variable {H : ℝ} (hH : 0 < H) (hs : (S.card:ℝ) ≤ H^2)
include hH hs

/-- First moment upper bound from the number of summands. -/
theorem abs_upper : test p z S (abs : ℝ → ℝ) ≤ H := by
  have hp (ω : Fin m → P) : 2*H*|subtotal z S ω| ≤ subtotal z S ω ^ 2 + H^2 := by
    linarith only [sq_nonneg (|subtotal z S ω| - H),sq_abs (subtotal z S ω)]
  have h := Avg.mono (independentSampleLaw p) hp
  rw [Avg.mul,Avg.add,Avg.constant] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*H)
  unfold test
  linarith only [h,second_le p z hz hb S,hs]

/-- The stated interval bound, free of divisibility or symmetry requirements. -/
theorem band_bound {T : ℝ} (hT : 0 ≤ T) :
    pairing p z z S * test p z S (band T) ≤ (T+2)*H := by
  have hp (ω : Fin m → P) :
      subtotal z S ω * clip T (subtotal z S ω) ≤ (T+2)*|subtotal z S ω| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (clip_bound hT _) (abs_nonneg _)
  have h := Avg.mono (independentSampleLaw p) hp
  rw [Avg.mul] at h
  exact (band_score p z S hz hb T).trans (h.trans (mul_le_mul_of_nonneg_left
    (abs_upper p z S hz hb hH hs) (by positivity)))

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
