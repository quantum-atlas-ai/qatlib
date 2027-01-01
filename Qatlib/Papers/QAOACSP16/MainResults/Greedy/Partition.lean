/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Mask
public import Qatlib.Papers.QAOACSP16.MainResults.Variance.Incidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The partition and its active-label counts

The partition is a uniform bit vector with true for a greedy
variable. The average square-root count follows from a first
moment bound and the deterministic upper bound by the degree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open PredicateFour.Typicality Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [DecidableEq V] {m k D : ℕ} (R : Fin m → Finset V)

/-- Exactly one greedy site on the scope, with name j. -/
def active (r : V → Bool) (j : V) :=
  (atVertex R j).filter fun i => matchOn (R i) (fun t => decide (t = j)) r

/-- A marked active clause contains its chosen greedy site. -/
theorem site {r : V → Bool} {i : Fin m} {j : V} (hi : i ∈ active R r j) :
    j ∈ R i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2

/-- The partition bit on the scope of an active clause. -/
theorem active_bit {r : V → Bool} {i : Fin m} {j t : V}
    (hi : i ∈ active R r j) (ht : t ∈ R i) : r t = decide (t = j) :=
  (Finset.mem_filter.mp hi).2 _ ht

/-- Each active clause belongs to precisely one greedy site. -/
theorem only_site {r : V → Bool} {i : Fin m} {j t : V}
    (hi : i ∈ active R r j) (hi' : i ∈ active R r t) : j = t := by
  have he := (active_bit R hi' (site R hi)).symm.trans (active_bit R hi (site R hi))
  simpa using he

/-- The number of active labels never exceeds the degree. -/
theorem active_le (r : V → Bool) (j : V) : (active R r j).card ≤ (atVertex R j).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

variable [Fintype V] (hw : ∀ i, (R i).card ≤ k)
include hw

/-- Unconditional form of (6.16), including the probability 1/2
that the marked site itself is on the greedy side. -/
theorem average_count (j : V) :
    (atVertex R j).card * (1/(2:ℝ)^k) ≤
      uniformCube.expect fun r => ((active R r j).card:ℝ) := by
  let g (i : Fin m) (r : V → Bool) : ℝ :=
    if matchOn (R i) (fun t => decide (t = j)) r then 1 else 0
  have he (r) : ((active R r j).card:ℝ) = ∑ i ∈ atVertex R j, g i r := by
    simp [active,g]
    congr 1
    ext i
    simp only [Finset.mem_filter]
  rw [funext he,Avg.collect uniformCube _ g]
  have hi (i) : 1/(2:ℝ)^k ≤ uniformCube.expect (g i) := match_lower (hw i) _
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => hi i)
  rw [Finset.sum_const,nsmul_eq_mul]

/-- Direct proof of (6.18) without requiring a strict event
at the mean of the active count. -/
theorem average_root (j : V) :
    1/(2:ℝ)^k * Real.sqrt (atVertex R j).card ≤
      uniformCube.expect fun r => Real.sqrt (active R r j).card := by
  let d := (atVertex R j).card
  rcases Nat.eq_zero_or_pos d with h|h
  · change _ * Real.sqrt d ≤ _
    rw [h,Nat.cast_zero,Real.sqrt_zero,mul_zero,← Avg.constant (uniformCube (V := V)) 0]
    exact Avg.mono uniformCube fun _ => Real.sqrt_nonneg _
  have hs (r : V → Bool) : ((active R r j).card:ℝ) ≤
      Real.sqrt d * Real.sqrt (active R r j).card := by
    refine le_trans (le_of_eq (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm) ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr (active_le R r j)))
      (Real.sqrt_nonneg _)
  have hl := (average_count R hw j).trans (Avg.mono uniformCube hs)
  rw [Avg.mul] at hl
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt d)
  refine le_trans (le_of_eq ?_) hl
  change Real.sqrt d * (_ * Real.sqrt d) = (d:ℝ) * _
  rw [mul_left_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),mul_comm]

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
