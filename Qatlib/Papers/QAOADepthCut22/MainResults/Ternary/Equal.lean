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
# Checking the branch after an equal pair

Each finite response is proposed at elaboration time and verified
by kernel reduction against the numerical recurrence.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Printed

open Checkpoint

private def partaaa : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 none).child 8 none).child 7 none).run 7)

private theorem partaaa_eq :
    ((((segment 10).child 9 none).child 8 none).child 7 none).run 7 = partaaa := by
  apply eq_of_beq
  decide +kernel

private def partaab : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 none).child 8 none).child 7 (some false)).run 7)

private theorem partaab_eq :
    ((((segment 10).child 9 none).child 8 none).child 7 (some false)).run 7 = partaab := by
  apply eq_of_beq
  decide +kernel

private def partaac : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 none).child 8 none).child 7 (some true)).run 7)

private theorem partaac_eq :
    ((((segment 10).child 9 none).child 8 none).child 7 (some true)).run 7 = partaac := by
  apply eq_of_beq
  decide +kernel

private def partaba : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 none).child 8 (some false)).child 7 none).run 7)

private theorem partaba_eq :
    ((((segment 10).child 9 none).child 8 (some false)).child 7 none).run 7 = partaba := by
  apply eq_of_beq
  decide +kernel

private def partabb : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 none).child 8 (some false)).child 7 (some false)).run 7)

private theorem partabb_eq :
    ((((segment 10).child 9 none).child 8 (some false)).child 7 (some false)).run 7 = partabb := by
  apply eq_of_beq
  decide +kernel

private def partabc : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 none).child 8 (some false)).child 7 (some true)).run 7)

private theorem partabc_eq :
    ((((segment 10).child 9 none).child 8 (some false)).child 7 (some true)).run 7 = partabc := by
  apply eq_of_beq
  decide +kernel

private def partaca : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 none).child 8 (some true)).child 7 none).run 7)

private theorem partaca_eq :
    ((((segment 10).child 9 none).child 8 (some true)).child 7 none).run 7 = partaca := by
  apply eq_of_beq
  decide +kernel

private def partacb : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 none).child 8 (some true)).child 7 (some false)).run 7)

private theorem partacb_eq :
    ((((segment 10).child 9 none).child 8 (some true)).child 7 (some false)).run 7 = partacb := by
  apply eq_of_beq
  decide +kernel

private def partacc : Record := by_elab
  return Lean.toExpr (((((segment 10).child 9 none).child 8 (some true)).child 7 (some true)).run 7)

private theorem partacc_eq :
    ((((segment 10).child 9 none).child 8 (some true)).child 7 (some true)).run 7 = partacc := by
  apply eq_of_beq
  decide +kernel

/-- The saved nine-site response after an equal pair. -/
def equalPair : Record := by_elab
  return Lean.toExpr (((segment 10).child 9 none).run 9)

/-- Equality of the saved response to the exact integer scan of that branch. -/
theorem equalPair_eq :
    ((segment 10).child 9 none).run 9 = equalPair := by
  refine Eq.trans
    (((segment 10).child 9 none).assemble 8
      ((((segment 10).child 9 none).child 8 none).assemble 7 partaaa_eq partaab_eq partaac_eq)
      ((((segment 10).child 9 none).child 8 (some false)).assemble 7 partaba_eq partabb_eq partabc_eq)
      ((((segment 10).child 9 none).child 8 (some true)).assemble 7 partaca_eq partacb_eq partacc_eq)) ?_
  apply eq_of_beq
  decide +kernel

end Printed

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
