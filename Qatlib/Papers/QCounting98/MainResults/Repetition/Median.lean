/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Repetition.Majority

@[expose] public section

/-!
# Strict numerical median windows and the cost of sorting the readings
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Repetition

open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open scoped Classical

/-- Failure of a strict accuracy window forces at least half the records to fall
outside that same open interval, including equality at either boundary. -/
theorem strict_witness (r : ℕ) (v : Fin (2 * r + 1) → ℝ) (a ε : ℝ)
    (h : ¬ |sortedBlockMedian r v - a| < ε) :
    r + 1 ≤ (univ.filter (fun i => ¬ |v i - a| < ε)).card := by
  let S := univ.filter (fun i => |v i - a| < ε)
  rcases S.eq_empty_or_nonempty with he | hs
  · have hu : univ.filter (fun i => ¬ |v i - a| < ε) = univ := by
      ext i
      have hi : i ∉ S := by simp [he]
      simpa [S] using hi
    rw [hu, card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, hm⟩ := S.exists_max_image (fun i => |v i - a|) hs
  have hl : |v j - a| < ε := (mem_filter.mp hj).2
  have he := heterogeneous_sorted_median_majority_witness r v a |v j - a| (abs_nonneg _)
    (hl.trans_le (not_lt.mp h))
  apply he.trans
  apply card_le_card
  intro i hi
  have hh := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, fun hx =>
    (not_lt.mpr (hm i (mem_filter.mpr ⟨mem_univ _, hx⟩))) hh⟩

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Exponential amplification of the event in a strict numerical window. -/
theorem strict_failure (p : FinDist X) (r : ℕ) (v : X → ℝ) (a ε δ : ℝ)
    (hδ : δ < 1 / 2) (hv : 1 - δ ≤ chance p (fun x => |v x - a| < ε)) :
    chance (batch p r)
      (fun ω => ¬ |sortedBlockMedian r (fun i => v (ω i)) - a| < ε) ≤
      (4 * δ * (1 - δ)) ^ r := by
  refine majority p r (fun x => ¬ |v x - a| < ε) _ δ hδ ?_
    (fun ω h => by convert! strict_witness r (fun i => v (ω i)) a ε h using 4)
  rw [exclude]
  linarith

/-- The numerical median can be recovered with a quadratic comparison bound.
The input list contains exactly one real value per measured label. -/
theorem median_cost (r : ℕ) (v : Fin (2 * r + 1) → ℝ) :
    (List.ofFn v).length = 2 * r + 1 ∧
      (insertionSortCounted (List.ofFn v)).2 ≤ (2 * r + 1) * (2 * r + 1) ∧
      (insertionSortCounted (List.ofFn v)).1.getD r 0 = sortedBlockMedian r v :=
  ⟨List.length_ofFn, by simpa using insertionSortCounted_cost_le (List.ofFn v), rfl⟩

end Qatlib.Papers.QCounting98.MainResults.Repetition
