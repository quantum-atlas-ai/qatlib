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
# Checking the ninth column of the fixed-angle transcript

Each smaller equality is checked independently by kernel reduction.
Their combination verifies the original, unpartitioned row.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Printed

open Checkpoint

private def parta : Record := by_elab
  return Lean.toExpr (((segment 8).child 7 none).run 7)

private theorem parta_eq :
    ((segment 8).child 7 none).run 7 = parta := by
  apply eq_of_beq
  decide +kernel

private def partb : Record := by_elab
  return Lean.toExpr (((segment 8).child 7 (some false)).run 7)

private theorem partb_eq :
    ((segment 8).child 7 (some false)).run 7 = partb := by
  apply eq_of_beq
  decide +kernel

private def partc : Record := by_elab
  return Lean.toExpr (((segment 8).child 7 (some true)).run 7)

private theorem partc_eq :
    ((segment 8).child 7 (some true)).run 7 = partc := by
  apply eq_of_beq
  decide +kernel

/-- Every component and coefficient guard in the ninth column. -/
theorem ninth : Checked 8 := by
  refine assembled (by decide)
    ((segment 8).assemble 7 parta_eq partb_eq partc_eq) ?_
  decide +kernel

end Printed

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
