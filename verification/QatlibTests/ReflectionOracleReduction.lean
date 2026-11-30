/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HiddenSubgrp04.MainResults.ReflectionOracleReduction

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.HiddenSubgrp04.MainResults
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit

/-! A strict consumer uses a three-point cyclic reflection with a fixed point. -/

example (ψ : QState ((Bool × ZMod 3) × (ZMod 3 × ZMod 3))) :
    QueryCount (pairedOracleWord (R := ZMod 3) (firstReflectionAddress (n := 3))
      secondReflectionAddress) = 2 := by
  have h : ∀ x y : ZMod 3, x * x = y * y ↔ y = x ∨ y = 0 - x := by decide
  exact (cyclic_reflection_reduction (fun x : ZMod 3 => x * x) 0 (by decide) h ψ).2.2.1
