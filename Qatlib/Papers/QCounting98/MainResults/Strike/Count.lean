/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Strike.Book
public import Qatlib.Papers.QCounting98.MainResults.Strike.Accuracy
public import Qatlib.Papers.QCounting98.MainResults.Strike.Confidence

@[expose] public section

/-!
# A finite strike-out counter with an explicit confidence and address-space guarantee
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

open Qatlib.Foundations.PureStateMath

/-- Each search uses at most `3(n+d)` rounds and halts on a verified hit.
The outer procedure never requests more than the known number of addresses. -/
def run (n d : ℕ) (F : X → Bool) : PMF (Finset X) :=
  collect (2*n) (3*(n+d)) F (2^n) ∅

/-- The numerical count is the number of stored addresses. -/
def answer (n d : ℕ) (F : X → Bool) : PMF ℕ :=
  (run n d F).map Finset.card

/-- The probability of finding *all* marked addresses is at least
`1-2^(-d)`. There is no prior knowledge of their number. -/
theorem succeeds {n : ℕ} (hN : Fintype.card X = 2^n) (d : ℕ) (F : X → Bool)
    (ht : 2 * (sourceMarked F).card ≤ Fintype.card X) :
    1 - ENNReal.ofReal ((1/2)^d) ≤ run n d F (sourceMarked F) := by
  apply confidence (n := n)
  exact covers _ _ (by rw [hN]; exact window n) ht (empty_subset _) (by omega)

/-- On every history, the record contains at most `t` addresses. Storing
`r` addresses uses exactly `nr` qubits in this implementation. -/
theorem records {n : ℕ} (hN : Fintype.card X = 2^n) (d : ℕ) (F : X → Bool)
    (hy : Y ∈ (run n d F).support) :
    Y ⊆ sourceMarked F ∧ Y.card ≤ (sourceMarked F).card ∧
      Nonempty (Store X Y.card ≃ Reg (n * Y.card)) ∧
      (Y.card = (sourceMarked F).card ↔ Y = sourceMarked F) := by
  have hs := (invariant _ _ _ (empty_subset _) hy).2.1
  exact ⟨hs, card_le_card hs, size hN _, fun he => eq_of_subset_of_card_le hs he.ge,
    fun he => congrArg Finset.card he⟩

/-- The probability of the correct count equals the probability of the
full list, so success uses exactly `t` address registers. -/
theorem exact_count {n : ℕ} (hN : Fintype.card X = 2^n) (d : ℕ) (F : X → Bool)
    (ht : 2 * (sourceMarked F).card ≤ Fintype.card X) :
    1 - ENNReal.ofReal ((1/2)^d) ≤ answer n d F (sourceMarked F).card ∧
      answer n d F (sourceMarked F).card = run n d F (sourceMarked F) := by
  suffices he : answer n d F (sourceMarked F).card = run n d F (sourceMarked F) from
    ⟨(succeeds hN d F ht).trans_eq he.symm, he⟩
  rw [answer, PMF.map_apply, tsum_eq_single (sourceMarked F)]
  · simp
  intro Y hy
  by_cases ho : Y ∈ (run n d F).support
  · have hn := mt (records hN d F ho).2.2.2.mp hy
    simp [Ne.symm hn]
  rw [PMF.mem_support_iff] at ho
  simp [not_not.mp ho]

end Qatlib.Papers.QCounting98.MainResults.Strike
