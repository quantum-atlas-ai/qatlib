/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Columns

meta import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Columns
import Lean.Elab.Term

@[expose] public section

/-!
# Checking the branch after a negative difference

Each finite response is proposed at elaboration time and verified
by kernel reduction against the numerical recurrence.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Printed

open Checkpoint

private def partcaa : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some true)).child 8 none).child 7 none).run 7)

private theorem partcaa_eq :
    ((((segment 10).child 9 (some true)).child 8 none).child 7 none).run 7 = partcaa := by
  apply eq_of_beq
  decide +kernel

private def partcab : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some true)).child 8 none).child 7 (some false)).run 7)

private theorem partcab_eq :
    ((((segment 10).child 9 (some true)).child 8 none).child 7 (some false)).run 7 = partcab := by
  apply eq_of_beq
  decide +kernel

private def partcac : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some true)).child 8 none).child 7 (some true)).run 7)

private theorem partcac_eq :
    ((((segment 10).child 9 (some true)).child 8 none).child 7 (some true)).run 7 = partcac := by
  apply eq_of_beq
  decide +kernel

private def partcba : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some true)).child 8 (some false)).child 7 none).run 7)

private theorem partcba_eq :
    ((((segment 10).child 9 (some true)).child 8 (some false)).child 7 none).run 7 = partcba := by
  apply eq_of_beq
  decide +kernel

private def partcbb : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some true)).child 8 (some false)).child 7 (some false)).run 7)

private theorem partcbb_eq :
    ((((segment 10).child 9 (some true)).child 8 (some false)).child 7 (some false)).run 7 = partcbb := by
  apply eq_of_beq
  decide +kernel

private def partcbc : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some true)).child 8 (some false)).child 7 (some true)).run 7)

private theorem partcbc_eq :
    ((((segment 10).child 9 (some true)).child 8 (some false)).child 7 (some true)).run 7 = partcbc := by
  apply eq_of_beq
  decide +kernel

private def partcca : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some true)).child 8 (some true)).child 7 none).run 7)

private theorem partcca_eq :
    ((((segment 10).child 9 (some true)).child 8 (some true)).child 7 none).run 7 = partcca := by
  apply eq_of_beq
  decide +kernel

private def partccb : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some true)).child 8 (some true)).child 7 (some false)).run 7)

private theorem partccb_eq :
    ((((segment 10).child 9 (some true)).child 8 (some true)).child 7 (some false)).run 7 = partccb := by
  apply eq_of_beq
  decide +kernel

private def partccc : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some true)).child 8 (some true)).child 7 (some true)).run 7)

private theorem partccc_eq :
    ((((segment 10).child 9 (some true)).child 8 (some true)).child 7 (some true)).run 7 = partccc := by
  apply eq_of_beq
  decide +kernel

/-- The saved nine-site response after a negative difference. -/
def negativePair : Record := by_elab
  return Lean.toExpr (((segment 10).child 9 (some true)).run 9)

/-- Equality of the saved response to the exact integer scan of that branch. -/
theorem negativePair_eq :
    ((segment 10).child 9 (some true)).run 9 = negativePair := by
  refine Eq.trans
    (((segment 10).child 9 (some true)).assemble 8
      ((((segment 10).child 9 (some true)).child 8 none).assemble 7 partcaa_eq partcab_eq partcac_eq)
      ((((segment 10).child 9 (some true)).child 8 (some false)).assemble 7 partcba_eq partcbb_eq partcbc_eq)
      ((((segment 10).child 9 (some true)).child 8 (some true)).assemble 7 partcca_eq partccb_eq partccc_eq)) ?_
  apply eq_of_beq
  decide +kernel

end Printed

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
