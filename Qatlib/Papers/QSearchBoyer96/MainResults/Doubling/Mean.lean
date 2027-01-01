/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Confidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expected gate and query counts of the literal doubling program
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw


/-- Expected value of charging one grid unit per one register label. -/
def mean (hN : 0 < N) (S : Finset (Fin N)) (k : ℕ) :=
  ∑ p, (program hN S k (cap N k)).prob p * spent (fun i => adaptiveGrid i) p

variable (hN : 0 < N) (S : Finset (Fin N)) (k : ℕ)

/-- Expected resource bound with no success conditioning or promise on
the distribution of earlier labels. -/
theorem mean_bound (hk : 16 ≤ k) (hs : 0 < S.card) :
    mean hN S k < 48*(k:ℝ)^2 * scale N S.card := by
  have ht : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hx := (fine_signal hs ht (by omega : 0 < k)).1
  have h := expected hN S k hk (covered N k hs).le hx
  unfold mean
  linarith only [h,(fine_grid hs ht (by omega : 0 < k)).2]

/-- Both resource estimates count every call up to and including the
stopping call, even on histories giving a wrong estimate or timeout. -/
theorem expected_costs (hk : 16 ≤ k) (hs : 0 < S.card) :
    let law := program hN S k (cap N k)
    (∑ p, law.prob p * (lookups p:ℝ)) < 48*(k:ℝ)^2 * scale N S.card ∧
    (∑ p, law.prob p * (gates p:ℝ)) < 240*(k:ℝ)^2 * scale N S.card := by
  let d := program hN S k (cap N k)
  have hm := mean_bound hN S k hk hs
  constructor
  · exact lt_of_le_of_lt (Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left (charged _ p).1 (d.nonneg p)) hm
  · have he : ∑ p, d.prob p * (gates p:ℝ) ≤ 5 * mean hN S k := by
      rw [mean,Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [mul_left_comm 5]
      exact mul_le_mul_of_nonneg_left (charged _ p).2 (d.nonneg p)
    exact lt_of_le_of_lt he (by linarith only [hm])

include hN in
/-- Every history, including the certain timeout for an empty marked set,
has a deterministic budget of order √N for fixed k. -/
theorem timeout_cost (hk : 0 < k) (p : Report (cap N k)) :
    (lookups p:ℝ) < 32*(k:ℝ)^2*sqrt N ∧
    (gates p:ℝ) < 160*(k:ℝ)^2*sqrt N := by
  have hl : calls p ≤ cap N k := by
    cases p with
    | none => exact le_rfl
    | some a => exact a.1.isLt
  have hb : spent (fun i => adaptiveGrid i) p ≤
      2 * (adaptiveGrid (fine N 1 k):ℝ) := by
    refine (grid_sum (calls p)).trans ?_
    rw [← Nat.cast_ofNat (n := 2),← Nat.cast_mul,← adaptiveGrid_succ]
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ hl))
  have hu := (fine_grid (by decide : 0 < 1) hN hk).2
  rw [scale,Nat.cast_one,Real.sqrt_one,div_one] at hu
  obtain ⟨ha,hb'⟩ := charged _ p
  constructor <;> linarith only [ha,hb',hu,hb]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
