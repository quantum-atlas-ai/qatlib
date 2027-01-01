/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Four.First
public import Qatlib.Papers.OrderedSearch06.MainResults.Four.Second
public import Qatlib.Papers.OrderedSearch06.MainResults.Four.Third
public import Qatlib.Papers.OrderedSearch06.MainResults.Four.Equality
public import Qatlib.Papers.OrderedSearch06.MainResults.Periods.Forward
public import Qatlib.Papers.OrderedSearch06.MainResults.Recursion.Search

@[expose] public section

/-!
# A full exact certificate for the four-query, 605-address algorithm
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Four

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Papers.OrderedInsert99.MainResults.Circle
open Qatlib.Papers.OrderedSearch06.SdpForm

/-- An exact four-query Laurent program on 605 addresses. Each of the
three positivity tests covers the entire unit circle. -/
theorem program : exactTIProgram 605 4 := by
  refine Periods.build evenCoeffs oddCoeffs normalized symmetric skewed ?_ ?_ ?_
  · rw [← initial]
    exact first_positive
  · rw [← middle]
    exact second_positive
  · rw [← final]
    exact third_positive

/-- The printed SDP, including E/605, I/605, unit trace and all signed
diagonal constraints, is feasible at the claimed four-query size. -/
theorem feasible : PaperSDP 605 4 := Recursion.characterization.mpr program

/-- A translation-invariant procedure satisfies the source criterion at
exactly four queries, without a numerical feasibility premise. -/
theorem invariant : PaperInvariantAlgorithm 605 4 :=
  (invariant_algorithm_iff_paper_sdp 605 4).mpr feasible

end Qatlib.Papers.OrderedSearch06.MainResults.Four
