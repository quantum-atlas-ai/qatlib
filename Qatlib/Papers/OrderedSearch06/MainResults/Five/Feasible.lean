/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Five.First
public import Qatlib.Papers.OrderedSearch06.MainResults.Five.Second
public import Qatlib.Papers.OrderedSearch06.MainResults.Five.Third
public import Qatlib.Papers.OrderedSearch06.MainResults.Five.Fourth
public import Qatlib.Papers.OrderedSearch06.MainResults.Five.Components
public import Qatlib.Papers.OrderedSearch06.MainResults.Periods.Five
public import Qatlib.Papers.OrderedSearch06.MainResults.Results.Bases
public import Qatlib.Papers.OrderedSearch06.MainResults.General.Optimal

@[expose] public section

/-!
# A fully certified five-query search on more than 5000 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Five

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Finset
open Qatlib.Papers.OrderedInsert99.MainResults.Circle


open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle

/-- The four explicit intermediate polynomials certify the lower bound
in the five-query row of Table I without an optimization oracle. -/
theorem program : exactTIProgram 5001 5 := by
  refine Periods.five (reflected leftWeight) skew (reflected rightWeight)
    (normalized _) (normalized _) (symmetric _) skewed (symmetric _) ?_ ?_ ?_ ?_
  · rw [← initial]
    exact first_positive
  · rw [← left_sum]
    exact second_positive
  · rw [← right_sum]
    exact third_positive
  · exact fourth_positive

/-- A feasible point with the two required matrix endpoints. -/
theorem feasible : PaperSDP 5001 5 := Recursion.characterization.mpr program

/-- An explicit integer size strictly beyond the source's 5000 cutoff. -/
theorem exceeds : ∃ n : ℕ, 5000 < n ∧ PaperSDP n 5 :=
  ⟨5001,by decide,feasible⟩

/-- A fixed circuit starts at basis zero, has five queries and six
explicit gates, and reads the correct gap on every translate. -/
theorem measured : Results.measured 5001 5 :=
  laurent_exact_insertion _ _ program

/-- Every length between 606 and 5001 admits a five-query procedure,
and every smaller budget fails in the exact comparison model. -/
theorem interval {n : ℕ} [NeZero n] (hl : 606 ≤ n) (hu : n ≤ 5001) :
    PaperSDP n 5 ∧ ∀ k < 5, ¬PaperSDP n k := by
  refine ⟨General.shorter hu feasible,fun k hk h => ?_⟩
  have he : n ≤ 605 := (General.size_iff (k := 4) (by decide)).mp
    (General.longer (show k ≤ 4 by omega) h)
  omega

end Qatlib.Papers.OrderedSearch06.MainResults.Five
