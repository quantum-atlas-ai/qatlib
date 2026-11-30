/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PrimalityOrd17.ScreenModel.FermatLiarIndex
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.PrimalityOrd17.ScreenModel

private def two : (ZMod 9)ˣ := ZMod.unitOfCoprime 2 (by decide)

private theorem two_witness :
    two ^ (9 - 1) ≠ 1 := by
  intro h
  have hval := congrArg (fun u : (ZMod 9)ˣ => (u : ZMod 9)) h
  have hbad : (2 : ZMod 9) ^ 8 ≠ 1 := by decide
  apply hbad
  simpa [two] using hval

example : Nat.card (ZMod 9)ˣ ≤ 2 * Nat.card {a : (ZMod 9)ˣ // a ^ (9 - 1) ≠ 1} :=
  units_le_twice_witnesses ⟨two, two_witness⟩
