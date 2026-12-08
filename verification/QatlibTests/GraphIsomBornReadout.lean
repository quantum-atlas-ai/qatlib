/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GraphIsom13.AdiabaticGI.BornReadout

set_option warningAsError true

open Qatlib.Papers.GraphIsom13.AdiabaticGI
open Qatlib.Papers.GraphIsom13.BinaryEncoding

/-- An ordinary consumer can use the independent-run bound for concrete graphs. -/
theorem graphIsomBornReadoutThree (G H : SimpleGraph (Fin 4))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (ψ : Bits 4 → ℂ)
    (h : expectedEnergy G H ψ ≤ 1 / 3) :
    jointRejectionMass G H ψ 3 ≤ 1 / 27 := by
  have hbound := (joint_rejection_le_of_energy G H ψ 3 (1 / 3) h).1
  norm_num at hbound ⊢
  exact hbound
