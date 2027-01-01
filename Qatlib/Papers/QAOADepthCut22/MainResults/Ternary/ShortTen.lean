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
# The separate depth-10 row of Table 4

After checking each finite partial result the verification combines
the pieces into the original row test at this depth.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Checkpoint

namespace Short

private def piece8a : Record := by_elab
  return Lean.toExpr (((beginAt data10.2 8).child 7 none).run 7)

private theorem piece8a_eq :
    ((beginAt data10.2 8).child 7 none).run 7 = piece8a := by
  apply eq_of_beq
  decide +kernel

private def piece8b : Record := by_elab
  return Lean.toExpr (((beginAt data10.2 8).child 7 (some false)).run 7)

private theorem piece8b_eq :
    ((beginAt data10.2 8).child 7 (some false)).run 7 = piece8b := by
  apply eq_of_beq
  decide +kernel

private def piece8c : Record := by_elab
  return Lean.toExpr (((beginAt data10.2 8).child 7 (some true)).run 7)

private theorem piece8c_eq :
    ((beginAt data10.2 8).child 7 (some true)).run 7 = piece8c := by
  apply eq_of_beq
  decide +kernel

private theorem column8 : Step 10 data10 8 := by
  refine partition
    ((beginAt data10.2 8).assemble 7 piece8a_eq piece8b_eq piece8c_eq) ?_
  decide +kernel

private def piece9aa : Record := by_elab
  return Lean.toExpr ((((beginAt data10.2 9).child 8 none).child 7 none).run 7)

private theorem piece9aa_eq :
    (((beginAt data10.2 9).child 8 none).child 7 none).run 7 = piece9aa := by
  apply eq_of_beq
  decide +kernel

private def piece9ab : Record := by_elab
  return Lean.toExpr ((((beginAt data10.2 9).child 8 none).child 7 (some false)).run 7)

private theorem piece9ab_eq :
    (((beginAt data10.2 9).child 8 none).child 7 (some false)).run 7 = piece9ab := by
  apply eq_of_beq
  decide +kernel

private def piece9ac : Record := by_elab
  return Lean.toExpr ((((beginAt data10.2 9).child 8 none).child 7 (some true)).run 7)

private theorem piece9ac_eq :
    (((beginAt data10.2 9).child 8 none).child 7 (some true)).run 7 = piece9ac := by
  apply eq_of_beq
  decide +kernel

private def piece9ba : Record := by_elab
  return Lean.toExpr ((((beginAt data10.2 9).child 8 (some false)).child 7 none).run 7)

private theorem piece9ba_eq :
    (((beginAt data10.2 9).child 8 (some false)).child 7 none).run 7 = piece9ba := by
  apply eq_of_beq
  decide +kernel

private def piece9bb : Record := by_elab
  return Lean.toExpr ((((beginAt data10.2 9).child 8 (some false)).child 7 (some false)).run 7)

private theorem piece9bb_eq :
    (((beginAt data10.2 9).child 8 (some false)).child 7 (some false)).run 7 = piece9bb := by
  apply eq_of_beq
  decide +kernel

private def piece9bc : Record := by_elab
  return Lean.toExpr ((((beginAt data10.2 9).child 8 (some false)).child 7 (some true)).run 7)

private theorem piece9bc_eq :
    (((beginAt data10.2 9).child 8 (some false)).child 7 (some true)).run 7 = piece9bc := by
  apply eq_of_beq
  decide +kernel

private def piece9ca : Record := by_elab
  return Lean.toExpr ((((beginAt data10.2 9).child 8 (some true)).child 7 none).run 7)

private theorem piece9ca_eq :
    (((beginAt data10.2 9).child 8 (some true)).child 7 none).run 7 = piece9ca := by
  apply eq_of_beq
  decide +kernel

private def piece9cb : Record := by_elab
  return Lean.toExpr ((((beginAt data10.2 9).child 8 (some true)).child 7 (some false)).run 7)

private theorem piece9cb_eq :
    (((beginAt data10.2 9).child 8 (some true)).child 7 (some false)).run 7 = piece9cb := by
  apply eq_of_beq
  decide +kernel

private def piece9cc : Record := by_elab
  return Lean.toExpr ((((beginAt data10.2 9).child 8 (some true)).child 7 (some true)).run 7)

private theorem piece9cc_eq :
    (((beginAt data10.2 9).child 8 (some true)).child 7 (some true)).run 7 = piece9cc := by
  apply eq_of_beq
  decide +kernel

private theorem column9 : Step 10 data10 9 := by
  refine partition
    ((beginAt data10.2 9).assemble 8
      (((beginAt data10.2 9).child 8 none).assemble 7 piece9aa_eq piece9ab_eq piece9ac_eq)
      (((beginAt data10.2 9).child 8 (some false)).assemble 7 piece9ba_eq piece9bb_eq piece9bc_eq)
      (((beginAt data10.2 9).child 8 (some true)).assemble 7 piece9ca_eq piece9cb_eq piece9cc_eq)) ?_
  decide +kernel

/-- At depth 10 the original four-place angles achieve the rounding
in Table 1. This is an evaluation at that fixed point. -/
theorem row10 : Rounded 10 := by
  have h : ∀ t : Fin 8, Step 10 data10 t := by decide +kernel
  refine certify 10 data10 ?_ ?_ ?_
  · apply eq_of_beq
    decide +kernel
  · intro t ht
    by_cases hl : t < 8
    · exact h ⟨t,hl⟩
    have : t = 8 ∨ t = 9 := by omega
    rcases this with rfl|rfl
    · exact column8
    · exact column9
  · decide +kernel

end Short

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
