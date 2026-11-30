/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.FiniteRings.IdealClosure
import Mathlib.Data.ZMod.Basic

set_option warningAsError true

open Qatlib.Foundations.FiniteRings

example :
    ((1 : ZMod 2), (0 : ZMod 2)) ∈
      leftProductClosureAt {((1 : ZMod 2), (0 : ZMod 2))}
        {((1 : ZMod 2), (1 : ZMod 2))} 1 := by
  let r : ZMod 2 × ZMod 2 := (1, 0)
  let x : ZMod 2 × ZMod 2 := (1, 1)
  have hx : x ∈ AddSubgroup.closure ({x} : Set (ZMod 2 × ZMod 2)) :=
    AddSubgroup.subset_closure (Set.mem_singleton x)
  change r ∈ leftProductStep {r} (AddSubgroup.closure ({x} : Set (ZMod 2 × ZMod 2)))
  have h := mul_mem_leftProductStep (Set.mem_singleton r) hx
  have hmul : r * x = r := by decide
  rw [hmul] at h
  exact h

example :
    ∃ n < Nat.card (ZMod 2 × ZMod 2),
      leftProductClosureAt Set.univ ({(1, 0)} : Set (ZMod 2 × ZMod 2)) (n + 1) =
        leftProductClosureAt Set.univ ({(1, 0)} : Set (ZMod 2 × ZMod 2)) n ∧
      leftProductClosureAt Set.univ ({(1, 0)} : Set (ZMod 2 × ZMod 2)) n =
        (Ideal.span ({(1, 0)} : Set (ZMod 2 × ZMod 2))).toAddSubgroup :=
  exists_stable_leftProductClosureAt_eq_span Set.univ _ Subring.closure_univ
