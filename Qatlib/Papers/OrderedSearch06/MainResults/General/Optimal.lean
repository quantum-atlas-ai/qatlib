/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Canonical
public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Table

@[expose] public section

/-!
# Global exact thresholds for two, three and four comparison queries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

open Qatlib.Concepts.OrderedOracle

/-- The precise upper side rules out every larger input, in every
finite workspace, even for a budget of at most k queries. -/
theorem table_lower (hk : k = 2 ∨ k = 3 ∨ k = 4) (hn : tableBaseN k < n)
    [Fintype ι] [DecidableEq ι] (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1)
    {E : Fin n → Finset ι} (hd : Separated E) :
    FixedSpaceQueryLowerBound (oracle a s) E 0 (k+1) :=
  lower (Nat.succ_le_of_lt hn) (Separation.table k hk).2 a hs hd

/-- The adjacent infeasibilities and restriction together yield a size
classification for the SDP for every positive input size. -/
theorem size_iff [NeZero n] (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    PaperSDP n k ↔ n ≤ tableBaseN k := by
  have hN : 0 < tableBaseN k := by rcases hk with rfl | rfl | rfl <;> decide
  let : NeZero (tableBaseN k) := ⟨hN.ne'⟩
  obtain ⟨hyes,hno⟩ := Separation.table k hk
  exact ⟨fun hp => le_of_not_gt fun hn => hno (shorter (Nat.succ_le_of_lt hn) hp),
    fun hn => shorter hn hyes⟩

/-- Since the small construction already runs on the doubled register,
no extra workspace or extra choice of gates can move the thresholds. -/
theorem measured_iff [NeZero n] (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    FixedSpaceQueryUpperBound
      (fun j : Fin n => comparisonPhase (NeZero.pos n) (fun i => decide (i < j)))
      (gapOutcomes (NeZero.pos n)) 0 k ↔ n ≤ tableBaseN k :=
  iff_doubled.symm.trans (size_iff hk)

/-- The source's translation-invariant search question has the same
answer at all sizes in these rows. For four queries, global optimality
goes beyond the adjacent tests in the source. -/
theorem invariant_iff [NeZero n] (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    PaperInvariantAlgorithm n k ↔ n ≤ tableBaseN k :=
  (invariant_algorithm_iff_paper_sdp n k).trans (size_iff hk)

end Qatlib.Papers.OrderedSearch06.MainResults.General
