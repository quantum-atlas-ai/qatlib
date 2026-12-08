/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.BlackBoxRing06.Generation.Additive

open Qatlib.Papers.BlackBoxRing06

example : AddSubgroup.closure (∅ : Set ℤ) = (NonUnitalSubring.closure ∅).toAddSubgroup :=
  closure_eq_iff.mpr (by simp)

example : oddResidueCount 33 = 17 :=
  odd_residue_count 16

example : 2 * oddResidueCount 33 > 33 :=
  odd_residue_exceeds_uniform 16
