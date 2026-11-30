/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NormalHSP03.KernelSampling

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.NormalHSP03.KernelSampling

variable {G ι : Type*} [Group G]

/-- An independent readout can be consumed by the kernel-intersection bound. -/
example [Fintype G] [Fintype ι] (F : Catalogue G ι) (hF : QuotientDimensions F)
    (H : Subgroup G) [H.Normal] (R : WeakFourierReadout F H 3) :
    failureMass F H R ≤ Fintype.card G * (1 / 2 : ℝ) ^ 3 :=
  failureMass_le F hF H R

/-- In the empty transcript the intersection is the whole group. -/
example (F : Catalogue G ι) (labels : Fin 0 → ι) :
    recoveredSubgroup F labels = ⊤ := by
  simp [recoveredSubgroup]

#print axioms labelWeight_eq_weak
#print axioms retention_le_half
#print axioms failureMass_le
