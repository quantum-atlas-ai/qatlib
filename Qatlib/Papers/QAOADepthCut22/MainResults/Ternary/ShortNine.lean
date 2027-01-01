/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.ShortData

meta import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.ShortData
import Lean.Elab.Term

@[expose] public section

/-!
# The separate depth-9 row of Table 4

After checking each finite partial result the verification combines
the pieces into the original row test at this depth.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Checkpoint

namespace Short

private def piece8a : Record := by_elab
  return Lean.toExpr (((beginAt data9.2 8).child 7 none).run 7)

private theorem piece8a_eq :
    ((beginAt data9.2 8).child 7 none).run 7 = piece8a := by
  apply eq_of_beq
  decide +kernel

private def piece8b : Record := by_elab
  return Lean.toExpr (((beginAt data9.2 8).child 7 (some false)).run 7)

private theorem piece8b_eq :
    ((beginAt data9.2 8).child 7 (some false)).run 7 = piece8b := by
  apply eq_of_beq
  decide +kernel

private def piece8c : Record := by_elab
  return Lean.toExpr (((beginAt data9.2 8).child 7 (some true)).run 7)

private theorem piece8c_eq :
    ((beginAt data9.2 8).child 7 (some true)).run 7 = piece8c := by
  apply eq_of_beq
  decide +kernel

private theorem column8 : Step 9 data9 8 := by
  refine partition
    ((beginAt data9.2 8).assemble 7 piece8a_eq piece8b_eq piece8c_eq) ?_
  decide +kernel

/-- At depth 9 the original four-place angles achieve the rounding
in Table 1. This is an evaluation at that fixed point. -/
theorem row9 : Rounded 9 := by
  have h : ∀ t : Fin 8, Step 9 data9 t := by decide +kernel
  refine certify 9 data9 ?_ ?_ ?_
  · apply eq_of_beq
    decide +kernel
  · intro t ht
    by_cases hl : t < 8
    · exact h ⟨t,hl⟩
    have : t = 8 := by omega
    subst t
    exact column8
  · decide +kernel

end Short

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
