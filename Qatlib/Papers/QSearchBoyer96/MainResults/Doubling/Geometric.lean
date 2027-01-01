/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Fine
public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Work
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Geometric resource bounds before and after the first fine grid
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw


/-- A doubled grid covers the sum of all the preceding sizes. -/
theorem grid_sum (j : ℕ) :
    ∑ i ∈ Finset.range j, (adaptiveGrid i:ℝ) ≤ adaptiveGrid j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,adaptiveGrid_succ,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [ih]

/-- Every much smaller grid can be accounted for together. -/
theorem signal_sum (N t j : ℕ) :
    ∑ i ∈ Finset.range j, signal N t (adaptiveGrid i)^2 ≤
      signal N t (adaptiveGrid j)^2 := by
  induction j with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using
      sq_nonneg (signal N t (adaptiveGrid 0))
  | succ j ih =>
    rw [Finset.sum_range_succ,grow,pow_one]
    linarith only [ih,sq_nonneg (signal N t (adaptiveGrid j))]

/-- A per-stage charge weighted by the probability that the sampler
actually uses that stage. -/
def bill (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ) :=
  reach hN S k i * adaptiveGrid i

variable (hN : 0 < N) (S : Finset (Fin N)) (k : ℕ)

theorem bill_le (i : ℕ) : bill hN S k i ≤ adaptiveGrid i :=
  mul_le_of_le_one_left (Nat.cast_nonneg _) (reach_le hN S k i)

/-- After the threshold, doubling is more than offset by the reduced
probability of continuing. -/
theorem contract (hk : 16 ≤ k) {j : ℕ}
    (hx : 8*(k:ℝ)^2 ≤ signal N S.card (adaptiveGrid j)) :
    2 * bill hN S k (j+1) ≤ bill hN S k j := by
  have hu := (late hN S k j hk hx).trans (penalty_small hk)
  have hv := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (reach_nonneg hN S k j) (Nat.cast_nonneg (adaptiveGrid j)))
  rw [bill,bill,reach_step,adaptiveGrid_succ,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hv]

/-- The total tail charge is at most twice the charge at its first index. -/
theorem tail (hk : 16 ≤ k) {j : ℕ}
    (hx : 8*(k:ℝ)^2 ≤ signal N S.card (adaptiveGrid j)) (d : ℕ) :
    ∑ i ∈ Finset.range d, bill hN S k (j+i) ≤ 2 * bill hN S k j := by
  induction d generalizing j with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,bill]
    exact mul_nonneg (by norm_num) (mul_nonneg (reach_nonneg _ _ _ _) (Nat.cast_nonneg _))
  | succ d ih =>
    have hx' : 8*(k:ℝ)^2 ≤ signal N S.card (adaptiveGrid (j+1)) := by
      rw [grow,pow_one]
      linarith only [hx,signal_nonneg N S.card (adaptiveGrid j)]
    rw [Finset.sum_range_succ',Nat.add_zero]
    have he : ∑ i ∈ Finset.range d, bill hN S k (j+(i+1)) =
        ∑ i ∈ Finset.range d, bill hN S k (j+1+i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (bill hN S k) (by omega)
    rw [he]
    linarith only [ih hx',contract hN S k hk hx]

/-- A uniform bound for every timeout beyond the first informative grid. -/
theorem expected (hk : 16 ≤ k) {j L : ℕ} (hL : j ≤ L)
    (hx : 8*(k:ℝ)^2 ≤ signal N S.card (adaptiveGrid j)) :
    ∑ p, (program hN S k L).prob p * spent (fun i => adaptiveGrid i) p ≤
      3 * adaptiveGrid j := by
  rw [by_stage]
  change ∑ i ∈ Finset.range L, bill hN S k i ≤ _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [Finset.sum_range_add]
  have he := (Finset.sum_le_sum (s := Finset.range j) fun i _ =>
    bill_le hN S k i).trans (grid_sum j)
  linarith only [he,tail hN S k hk hx d,bill_le hN S k j]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
