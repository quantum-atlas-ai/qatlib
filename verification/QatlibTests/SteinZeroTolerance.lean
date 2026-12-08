/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SteinStrong99.MainResults.ZeroTolerance

set_option autoImplicit false
set_option warningAsError true

open Filter Qatlib.Papers.SteinStrong99.MainResults
open Qatlib.Concepts.LindbladFlow.GkslSemigroup (relativeEntropy)
open scoped Topology

example {n : ℕ} (E : POVM (Fin 2) (CopyBasis n)) (h : typeI (E.mats 0).mat ≤ 0) :
    (E.mats 0).mat = 1 :=
  zero_typeI_forces_acceptance (binaryPOVM_isTest E) h

example (n : ℕ) : bestSecondKind n 0 = 1 :=
  bestSecondKind_zero n

example :
    ¬ Tendsto (fun n : ℕ => Real.log (bestSecondKind n 0) / (n : ℝ)) atTop
      (𝓝 (- relativeEntropy nullState altState)) :=
  printed_zero_tolerance_limit_false
