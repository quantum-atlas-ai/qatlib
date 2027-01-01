/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Strike.Attempt

@[expose] public section

/-!
# Exclude stored addresses and stop at the first failed finite search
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

/-- The queried predicate after all addresses in `L` have been struck out. -/
def remaining (F : X → Bool) (L : Finset X) (x : X) : Bool :=
  F x && decide (x ∉ L)

omit [Nonempty X] in
theorem remaining_set (F : X → Bool) (L : Finset X) :
    sourceMarked (remaining F L) = sourceMarked F \ L := by
  ext
  simp [sourceMarked, remaining]

omit [Nonempty X] in
theorem fresh (hf : remaining F L x = true) :
    x ∈ sourceMarked F ∧ x ∉ L := by
  simpa [sourceMarked, remaining] using hf

/-- A successful search inserts exactly one fresh solution. A failed
search ends the procedure and the number of stored addresses is read out.
The public call starts with an empty store and at most `|X|` searches. -/
def collect (l k : ℕ) (F : X → Bool) : ℕ → Finset X → PMF (Finset X)
  | 0, L => PMF.pure L
  | r+1, L => (attempt l k (remaining F L)).bind fun
    | none => PMF.pure L
    | some x => collect l k F r (insert x L)

/-- The store can only grow, by at most one address per search. No
output history, even one stopped too early, contains an erroneous item. -/
theorem invariant (l k r : ℕ) (hL : L ⊆ sourceMarked F)
    (hy : Y ∈ (collect l k F r L).support) :
    L ⊆ Y ∧ Y ⊆ sourceMarked F ∧ Y.card ≤ L.card + r := by
  induction r generalizing L with
  | zero =>
    have he : Y = L := by simpa [collect, PMF.mem_support_pure_iff] using hy
    subst Y
    exact ⟨Subset.rfl, hL, by simp⟩
  | succ r ih =>
    rw [collect] at hy
    obtain ⟨o, ho, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    cases o with
    | none =>
      have he : Y = L := by simpa [PMF.mem_support_pure_iff] using hy
      subst Y
      exact ⟨Subset.rfl, hL, by omega⟩
    | some x =>
      obtain ⟨hi, hx⟩ := fresh (verifiable l k _ x ho)
      obtain ⟨h₁,h₂,h₃⟩ := ih (insert_subset hi hL) hy
      rw [card_insert_of_notMem hx] at h₃
      exact ⟨(subset_insert x L).trans h₁, h₂, by omega⟩

/-- Once all solutions have been stored, further attempts cannot alter the
store. This also handles the all-zero input without a stopping oracle. -/
theorem complete (l k r : ℕ) (F : X → Bool) :
    collect l k F r (sourceMarked F) (sourceMarked F) = 1 := by
  apply (PMF.apply_eq_one_iff _ _).mpr
  have unique (Y : Finset X) (hy : Y ∈ (collect l k F r (sourceMarked F)).support) :
      Y = sourceMarked F := by
    have hs := invariant l k r Subset.rfl hy
    exact Subset.antisymm hs.2.1 hs.1
  obtain ⟨Z, hz⟩ := (collect l k F r (sourceMarked F)).support_nonempty
  ext Y
  rw [Set.mem_singleton_iff]
  exact ⟨unique Y, fun he => (he.trans (unique Z hz).symm).symm ▸ hz⟩

end Qatlib.Papers.QCounting98.MainResults.Strike
