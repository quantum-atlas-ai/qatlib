/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Bounds.Comparison
public import Qatlib.Papers.OrderedSearch06.MainResults.Results.Sorting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finite-size qualifications to the continuous search and sorting expressions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Results

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle

/-- At size two the continuous expression in equation (40) is less
than one, but exact search still requires at least one comparison. -/
theorem integer_required :
    searchQueryBound 2 < 1 ∧ ∀ k : ℕ, General.EquationSeven 2 k → 1 ≤ k := by
  constructor
  · rw [← formula,Real.logb_self_eq_one (by norm_num),mul_one]
    linarith only [improvement.2]
  · exact fun _ h => (General.budget (by decide : 2 ≤ 5001)).mp h

/-- On a two-element list, the charged 605-way insertion procedure
uses four queries. The unrounded sorting expression is below one. -/
theorem finite_sort (x y : ℕ) :
    (sortWithSearch base [x,y]).2 = 4 ∧ sortingQueryBound 2 < 1 := by
  constructor
  · have he := (sorting [x,y]).2.2.1
    rw [he]
    simp only [List.length_cons,List.length_nil]
    decide +kernel
  · rw [show sortingQueryBound 2 = 2 * searchQueryBound 2 from by
        rw [sortingQueryBound,searchQueryBound];ring,
      ← formula,Real.logb_self_eq_one (by norm_num),mul_one]
    linarith only [improvement.2]

end Qatlib.Papers.OrderedSearch06.MainResults.Results
