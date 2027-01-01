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
# Checking the branch after a positive difference

Each finite response is proposed at elaboration time and verified
by kernel reduction against the numerical recurrence.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Printed

open Checkpoint

private def partbaa : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some false)).child 8 none).child 7 none).run 7)

private theorem partbaa_eq :
    ((((segment 10).child 9 (some false)).child 8 none).child 7 none).run 7 = partbaa := by
  apply eq_of_beq
  decide +kernel

private def partbab : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some false)).child 8 none).child 7 (some false)).run 7)

private theorem partbab_eq :
    ((((segment 10).child 9 (some false)).child 8 none).child 7 (some false)).run 7 = partbab := by
  apply eq_of_beq
  decide +kernel

private def partbac : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some false)).child 8 none).child 7 (some true)).run 7)

private theorem partbac_eq :
    ((((segment 10).child 9 (some false)).child 8 none).child 7 (some true)).run 7 = partbac := by
  apply eq_of_beq
  decide +kernel

private def partbba : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some false)).child 8 (some false)).child 7 none).run 7)

private theorem partbba_eq :
    ((((segment 10).child 9 (some false)).child 8 (some false)).child 7 none).run 7 = partbba := by
  apply eq_of_beq
  decide +kernel

private def partbbb : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some false)).child 8 (some false)).child 7 (some false)).run 7)

private theorem partbbb_eq :
    ((((segment 10).child 9 (some false)).child 8 (some false)).child 7 (some false)).run 7 = partbbb := by
  apply eq_of_beq
  decide +kernel

private def partbbc : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some false)).child 8 (some false)).child 7 (some true)).run 7)

private theorem partbbc_eq :
    ((((segment 10).child 9 (some false)).child 8 (some false)).child 7 (some true)).run 7 = partbbc := by
  apply eq_of_beq
  decide +kernel

private def partbca : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some false)).child 8 (some true)).child 7 none).run 7)

private theorem partbca_eq :
    ((((segment 10).child 9 (some false)).child 8 (some true)).child 7 none).run 7 = partbca := by
  apply eq_of_beq
  decide +kernel

private def partbcb : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some false)).child 8 (some true)).child 7 (some false)).run 7)

private theorem partbcb_eq :
    ((((segment 10).child 9 (some false)).child 8 (some true)).child 7 (some false)).run 7 = partbcb := by
  apply eq_of_beq
  decide +kernel

private def partbcc : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 (some false)).child 8 (some true)).child 7 (some true)).run 7)

private theorem partbcc_eq :
    ((((segment 10).child 9 (some false)).child 8 (some true)).child 7 (some true)).run 7 = partbcc := by
  apply eq_of_beq
  decide +kernel

/-- The saved nine-site response after a positive difference. -/
def positivePair : Record := by_elab
  return Lean.toExpr (((segment 10).child 9 (some false)).run 9)

/-- Equality of the saved response to the exact integer scan of that branch. -/
theorem positivePair_eq :
    ((segment 10).child 9 (some false)).run 9 = positivePair := by
  refine Eq.trans
    (((segment 10).child 9 (some false)).assemble 8
      ((((segment 10).child 9 (some false)).child 8 none).assemble 7 partbaa_eq partbab_eq partbac_eq)
      ((((segment 10).child 9 (some false)).child 8 (some false)).assemble 7 partbba_eq partbbb_eq partbbc_eq)
      ((((segment 10).child 9 (some false)).child 8 (some true)).assemble 7 partbca_eq partbcb_eq partbcc_eq)) ?_
  apply eq_of_beq
  decide +kernel

end Printed

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
