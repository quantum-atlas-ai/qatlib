/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Mask
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From actual lookup measurements to the exact mass and cost of each terminal trace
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

open Qatlib.Papers.QSearchBoyer96.MainResults.Table
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SparseEvo.RowOracle

variable {b : ℕ} (M : Finset (Fin N)) (v : BitVec b) (T : Fin N → BitVec b)

/-- Probability of measuring i and accepting it after looking up T i. -/
def reported (j : ℕ) (i : Fin N) :=
  if masked M v i (T i) then
    MeasureProb (measured M v j T) (({i} : Finset (Fin N)) ×ˢ Finset.univ) else 0

/-- Each verified output agrees with the trace model. -/
theorem reported_eq (hN : 0 < N) (j : ℕ) (i : Fin N) :
    reported M v T j i = CheckedOutputMass (hits T v \ M) j i := by
  have h := search_checked_attempt (show 0 < Fintype.card (Fin N) by simpa) (hits T v \ M) j
  rw [h.2.1,reported,event,MeasureProb,Finset.sum_singleton]
  simp only [masked,decide_eq_true_iff,Finset.mem_sdiff,member,and_comm]

/-- Joint measurement law after choosing an iteration count uniformly
from 0 through m−1. The none outcome permits a fresh attempt. -/
def trial (m : ℕ) (j : Fin m) (o : Option (Fin N)) : ℝ :=
  (match o with
    | none => 1 - ∑ i, reported M v T j.val i
    | some i => reported M v T j.val i) / m

theorem trial_eq (hN : 0 < N) (m : ℕ) (j : Fin m) (o : Option (Fin N)) :
    trial M v T m j o = AttemptMass (hits T v \ M) m (j,o) := by
  have h := (search_checked_attempt
    (show 0 < Fintype.card (Fin N) by simpa) (hits T v \ M) j.val).2.2.2.1
  have he := reported_eq M v T hN j.val
  cases o with
  | none =>
    change (1 - ∑ i, reported M v T j.val i)/m = CheckedRejectMass (hits T v \ M) j.val / m
    simp_rw [he]
    rw [sub_eq_iff_eq_add.mpr (by rw [add_comm];exact h.symm)]
  | some i => exact congrArg (· / (m:ℝ)) (he i)

/-- Each term in the enumeration program can be generated from the
original table and the recorded exclusion mask alone. -/
theorem trace_weight (hN : 0 < N) (x : Trace N) :
    weight (hits T v \ M) x =
      (∏ j : Fin x.1, trial M v T (sizes N j.val) (x.2.1 j) none) *
      trial M v T (sizes N x.1) x.2.2.1 (some x.2.2.2) := by
  simp_rw [trial_eq M v T hN]
  rfl

/-- Number of actual lookup queries in an iteration-and-check attempt. -/
def access (j : ℕ) :=
  QueryCount (attempt M v j) + QueryCount ([Step.query] : Circuit (Fin N × BitVec b))

/-- The clock bound used in the strike-out theorem is the sum of actual
data queries over all failures and the final hit. -/
theorem trace_time (hN : 0 < N) (x : Trace N) :
    time x = (∑ j : Fin x.1, access M v (x.2.1 j).val) + access M v x.2.2.1.val := by
  have he : ∀ i, access M v i = 2*i+1 := fun i => (lookup_count M v hN i).2
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,time,SourceLookupClock,TerminalCost,TerminalIterations,
    HistoryIterations]
  ring

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
