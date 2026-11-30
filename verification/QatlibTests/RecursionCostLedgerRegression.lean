/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.QueryBridges.RecursionCostLedger
import Mathlib.Tactic.NormNum

namespace QatlibTests.RecursionCostLedgerRegression

open Qatlib.Concepts.QueryBridges.RecursionCostLedger

private def leaf : Cost := ⟨5, 2, 3⟩
private def inner : Layer := ⟨⟨4, 1, 2⟩, 2, 1, 3, 1, 1⟩
private def outer : Layer := ⟨⟨7, 3, 1⟩, 1, 2, 1, 4, 2⟩
private def idle : Layer := ⟨⟨7, 3, 1⟩, 0, 2, 1, 4, 2⟩

example : (recursiveCost [outer, inner] leaf).time = 435 := by decide
example : (recursiveCost [outer, inner] leaf).queries = 138 := by decide
example : (recursiveCost [outer, inner] leaf).ancillas = 6 := by decide
example : (recursiveCost [idle, outer, inner] leaf).time = 51 := by decide
example : (recursiveCost [idle, outer, inner] leaf).ancillas = 5 := by decide
example : affineBound 3 2 4 3 = 53 := by decide

example : recursiveFailure [(outer, 0), (inner, 1 / 20)] (1 / 20) = 1 / 512 := by
  norm_num [recursiveFailure, failureStep, Layer.trials, Layer.trialChildCalls, outer, inner, min_def]

end QatlibTests.RecursionCostLedgerRegression
