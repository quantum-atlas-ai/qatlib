/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.ShortData
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Individual printed inputs of depths two through eight

The input tables are unrelated to the earlier partial columns of
the eleven-layer transcript. All local guards, triggered interactions
and entries are checked separately for each list.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Short

private theorem row2 : Rounded 2 := by
  have h : ∀ t : Fin 2, Step 2 data2 t := by decide +kernel
  refine certify 2 data2 ?_ (fun t ht => h ⟨t,ht⟩) ?_
  · apply eq_of_beq
    decide +kernel
  · decide +kernel

private theorem row3 : Rounded 3 := by
  have h : ∀ t : Fin 3, Step 3 data3 t := by decide +kernel
  refine certify 3 data3 ?_ (fun t ht => h ⟨t,ht⟩) ?_
  · apply eq_of_beq
    decide +kernel
  · decide +kernel

private theorem row4 : Rounded 4 := by
  have h : ∀ t : Fin 4, Step 4 data4 t := by decide +kernel
  refine certify 4 data4 ?_ (fun t ht => h ⟨t,ht⟩) ?_
  · apply eq_of_beq
    decide +kernel
  · decide +kernel

private theorem row5 : Rounded 5 := by
  have h : ∀ t : Fin 5, Step 5 data5 t := by decide +kernel
  refine certify 5 data5 ?_ (fun t ht => h ⟨t,ht⟩) ?_
  · apply eq_of_beq
    decide +kernel
  · decide +kernel

private theorem row6 : Rounded 6 := by
  have h : ∀ t : Fin 6, Step 6 data6 t := by decide +kernel
  refine certify 6 data6 ?_ (fun t ht => h ⟨t,ht⟩) ?_
  · apply eq_of_beq
    decide +kernel
  · decide +kernel

private theorem row7 : Rounded 7 := by
  have h : ∀ t : Fin 7, Step 7 data7 t := by decide +kernel
  refine certify 7 data7 ?_ (fun t ht => h ⟨t,ht⟩) ?_
  · apply eq_of_beq
    decide +kernel
  · decide +kernel

private theorem row8 : Rounded 8 := by
  have h : ∀ t : Fin 8, Step 8 data8 t := by decide +kernel
  refine certify 8 data8 ?_ (fun t ht => h ⟨t,ht⟩) ?_
  · apply eq_of_beq
    decide +kernel
  · decide +kernel

/-- The separate inputs of Table 4 at depths two through eight
achieve exactly the four-place rounding recorded in Table 1. -/
theorem through_eight (p : ℕ) (hp : 2 ≤ p) (hu : p ≤ 8) : Rounded p := by
  interval_cases p
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8

end Short

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
