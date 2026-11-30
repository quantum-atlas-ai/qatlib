/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.SymGroupRep.SpechtModules

open Qatlib.Foundations.SymGroupRep

noncomputable example (shape : YoungDiagram) :
    Representation ℚ (YoungPerm shape)
      (RestrictScalars ℚ (YoungGroupAlgebra shape) (SpechtModule (labelYoungDiagram shape))) :=
  spechtRepresentation (labelYoungDiagram shape)

example (shape : YoungDiagram) :
    ((spechtGenerator (labelYoungDiagram shape)).val).coeff 1 = 1 :=
  youngSymmetrizer_coeff_one _

example (shape : YoungDiagram) : spechtGenerator (labelYoungDiagram shape) ≠ 0 :=
  spechtGenerator_ne_zero _
