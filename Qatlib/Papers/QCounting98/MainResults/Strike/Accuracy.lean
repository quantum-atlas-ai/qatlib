/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Strike.Collect
public import Qatlib.Papers.QCounting98.MainResults.Strike.Advance

@[expose] public section

/-!
# Failure over the adaptively chosen sequence of residual predicates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Strike

open Real (pi sqrt)
open scoped ENNReal
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Search
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

open Finset hiding pi
variable {F : X → Bool} {L Y : Finset X} {x : X}

/-- If there is room for all remaining insertions, the total failure
probability is at most the number of attempts times the per-search bound.
No independence between the successive residual predicates is assumed. -/
theorem covers {l : ℕ} (k r : ℕ) (hm : sqrt (Fintype.card X) ≤ qSearchWindow l)
    (ht : 2 * (sourceMarked F).card ≤ Fintype.card X) (hL : L ⊆ sourceMarked F)
    (hr : (sourceMarked F).card ≤ L.card + r) :
    1 ≤ collect l k F r L (sourceMarked F) + (r : ℝ≥0∞) * (ENNReal.ofReal (3 / 4)) ^ k := by
  induction r generalizing L with
  | zero =>
    have he := Finset.eq_of_subset_of_card_le hL (by simpa using hr)
    subst L
    rw [complete]
    exact le_self_add
  | succ r ih =>
    by_cases he : L = sourceMarked F
    · subst L
      rw [complete]
      exact le_self_add
    have hl : L.card < (sourceMarked F).card := lt_of_not_ge fun h =>
      he (Finset.eq_of_subset_of_card_le hL h)
    have hc := remaining_set F L
    have hs : (sourceMarked (remaining F L)).card = (sourceMarked F).card - L.card := by
      rw [hc, card_sdiff_of_subset hL]
    have hf := fails k (remaining F L) hm (by omega) (by omega)
    rw [collect, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    apply le_trans _ (add_le_add le_rfl hf)
    apply bind_step
    intro y hy
    obtain ⟨hi, hn⟩ := fresh (verifiable l k _ y hy)
    apply ih (insert_subset hi hL)
    rw [card_insert_of_notMem hn]
    omega

end Qatlib.Papers.QCounting98.MainResults.Strike
