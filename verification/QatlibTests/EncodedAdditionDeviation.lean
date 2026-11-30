/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.RSAFactoring19.MainResults.ApproximationError.EncodedAddition
import Mathlib.Tactic.NormNum

set_option warningAsError true

namespace QatlibTests

open Qatlib.Papers.RSAFactoring19

example : cosetAddWord 5 16 4 4 0 % 5 = 3 := by decide

example : 10 ≤ cosetAddWord 5 16 4 4 1 := by decide

example : runwayDecode 2 4 (runwayAddWords 2 4 2 1 (runwayEncode 2 4 1 0)) = 2 := by
  decide

example : runwayDecode 2 4 (runwayAddWords 2 4 2 1 (runwayEncode 2 4 1 1)) = 6 := by
  decide

example (g : ℤ) :
    ((Finset.univ.filter (fun c : Fin (2 ^ 3) =>
      runwayDecode 16 16 (runwayAddWords 16 16 (2 ^ 3) (-9) (runwayEncode 16 16 g c.val)) ≠
        (g - 9) % (16 * 16))).card : ℝ) / (2 ^ 3 : ℕ) ≤ 1 / (2 : ℝ) ^ 3 := by
  simpa [sub_eq_add_neg] using runway_addition_deviation_le (B := 16) (by norm_num) 16 g (-9) 3

end QatlibTests
