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
# Checking the tenth column of the fixed-angle transcript

Each smaller equality is checked independently by kernel reduction.
Their combination verifies the original, unpartitioned row.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Printed

open Checkpoint

private def partaa : Record := by_elab
  return Lean.toExpr ((((segment 9).child 8 none).child 7 none).run 7)

private theorem partaa_eq :
    (((segment 9).child 8 none).child 7 none).run 7 = partaa := by
  apply eq_of_beq
  decide +kernel

private def partab : Record := by_elab
  return Lean.toExpr ((((segment 9).child 8 none).child 7 (some false)).run 7)

private theorem partab_eq :
    (((segment 9).child 8 none).child 7 (some false)).run 7 = partab := by
  apply eq_of_beq
  decide +kernel

private def partac : Record := by_elab
  return Lean.toExpr ((((segment 9).child 8 none).child 7 (some true)).run 7)

private theorem partac_eq :
    (((segment 9).child 8 none).child 7 (some true)).run 7 = partac := by
  apply eq_of_beq
  decide +kernel

private def partba : Record := by_elab
  return Lean.toExpr ((((segment 9).child 8 (some false)).child 7 none).run 7)

private theorem partba_eq :
    (((segment 9).child 8 (some false)).child 7 none).run 7 = partba := by
  apply eq_of_beq
  decide +kernel

private def partbb : Record := by_elab
  return Lean.toExpr ((((segment 9).child 8 (some false)).child 7 (some false)).run 7)

private theorem partbb_eq :
    (((segment 9).child 8 (some false)).child 7 (some false)).run 7 = partbb := by
  apply eq_of_beq
  decide +kernel

private def partbc : Record := by_elab
  return Lean.toExpr ((((segment 9).child 8 (some false)).child 7 (some true)).run 7)

private theorem partbc_eq :
    (((segment 9).child 8 (some false)).child 7 (some true)).run 7 = partbc := by
  apply eq_of_beq
  decide +kernel

private def partca : Record := by_elab
  return Lean.toExpr ((((segment 9).child 8 (some true)).child 7 none).run 7)

private theorem partca_eq :
    (((segment 9).child 8 (some true)).child 7 none).run 7 = partca := by
  apply eq_of_beq
  decide +kernel

private def partcb : Record := by_elab
  return Lean.toExpr ((((segment 9).child 8 (some true)).child 7 (some false)).run 7)

private theorem partcb_eq :
    (((segment 9).child 8 (some true)).child 7 (some false)).run 7 = partcb := by
  apply eq_of_beq
  decide +kernel

private def partcc : Record := by_elab
  return Lean.toExpr ((((segment 9).child 8 (some true)).child 7 (some true)).run 7)

private theorem partcc_eq :
    (((segment 9).child 8 (some true)).child 7 (some true)).run 7 = partcc := by
  apply eq_of_beq
  decide +kernel

/-- Every component and coefficient guard in the tenth column. -/
theorem tenth : Checked 9 := by
  refine assembled (by decide)
    ((segment 9).assemble 8
      (((segment 9).child 8 none).assemble 7 partaa_eq partab_eq partac_eq)
      (((segment 9).child 8 (some false)).assemble 7 partba_eq partbb_eq partbc_eq)
      (((segment 9).child 8 (some true)).assemble 7 partca_eq partcb_eq partcc_eq)) ?_
  decide +kernel

end Printed

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
