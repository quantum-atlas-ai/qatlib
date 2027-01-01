/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.ShortForm

meta import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.ShortForm
import Lean.Elab.Term

@[expose] public section

/-!
# Candidate rows and coefficient arrays for the remaining fixed inputs

A generated array contains only natural numbers. It is consumed by
a separate verification theorem that checks the angles, all earlier
entries and the last signed readout.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Short

/-- Generated integer data for the separate depth-2 angle list. -/
def data2 : Data := by_elab return Lean.toExpr (propose 2)

/-- Generated integer data for the separate depth-3 angle list. -/
def data3 : Data := by_elab return Lean.toExpr (propose 3)

/-- Generated integer data for the separate depth-4 angle list. -/
def data4 : Data := by_elab return Lean.toExpr (propose 4)

/-- Generated integer data for the separate depth-5 angle list. -/
def data5 : Data := by_elab return Lean.toExpr (propose 5)

/-- Generated integer data for the separate depth-6 angle list. -/
def data6 : Data := by_elab return Lean.toExpr (propose 6)

/-- Generated integer data for the separate depth-7 angle list. -/
def data7 : Data := by_elab return Lean.toExpr (propose 7)

/-- Generated integer data for the separate depth-8 angle list. -/
def data8 : Data := by_elab return Lean.toExpr (propose 8)

/-- Generated integer data for the separate depth-9 angle list. -/
def data9 : Data := by_elab return Lean.toExpr (propose 9)

/-- Generated integer data for the separate depth-10 angle list. -/
def data10 : Data := by_elab return Lean.toExpr (propose 10)

end Short

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
