/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Traces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Timeout mass and expected cost of a capped verified search
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Strike

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount


variable (A : Finset (Fin N)) (B : ℕ)

/-- The algorithm pays for at most B table accesses and only reports
indices already verified by that time. -/
def miss := 1 - ∑ x ∈ early N B, weight A x

/-- Count any unused lookups at timeout as spent. This upper accounting
does not require knowing whether a solution remains. -/
def charge := miss A B * B + ∑ x ∈ early N B, weight A x * time x

theorem empty_weight (hN : 0 < N) (x : Trace N) :
    weight (∅ : Finset (Fin N)) x = 0 :=
  (verified hN _ x).2 (Finset.notMem_empty _)

theorem empty_miss (hN : 0 < N) : miss (∅ : Finset (Fin N)) B = 1 := by
  simp [miss,empty_weight hN]

theorem empty_charge (hN : 0 < N) : charge (∅ : Finset (Fin N)) B = B := by
  simp [charge,empty_weight hN,empty_miss B hN]

theorem miss_nonneg (hN : 0 < N) : 0 ≤ miss A B := by
  by_cases hA : 0 < A.card
  · apply sub_nonneg.mpr
    exact ((total A hA).summable.sum_le_tsum (early N B)
      (fun x _ => (verified hN A x).1)).trans_eq (total A hA).tsum_eq
  · rw [Finset.card_eq_zero.mp (by omega : A.card = 0),empty_miss B hN]
    norm_num

theorem miss_le (hN : 0 < N) : miss A B ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun x _ => (verified hN A x).1)

theorem timeouts (hN : 0 < N) : miss A B * B ≤ charge A B :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun x _ =>
    mul_nonneg (verified hN A x).1 (Nat.cast_nonneg _))

/-- Capping can only reduce the expected cost. The finite sum of
cost-minus-B is bounded by its full sum because the omitted terms are
nonnegative, even though the included terms may be negative. -/
theorem charge_le (hN : 0 < N) (hA : 0 < A.card) :
    charge A B ≤ 19 * (sqrt N / sqrt A.card) := by
  obtain ⟨q,hq,hu⟩ := mean A hA
  have hd := hq.sub ((total A hA).mul_right (B:ℝ))
  have hp := hd.summable.sum_le_tsum (early N B) (by
    intro x hx
    have h : B < time x := lt_of_not_ge (fun h => hx (mem_early.mpr h))
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h.le)
      (verified hN A x).1))
  rw [hd.tsum_eq] at hp
  change ∑ x ∈ early N B, (weight A x * (time x:ℝ) - weight A x * B) ≤ _ at hp
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at hp
  rw [charge,miss]
  linarith only [hu,hp]

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
