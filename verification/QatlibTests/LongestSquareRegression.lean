/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NearString21.SquareReduction

open Qatlib.Foundations.SquareWords.Model

private def singletonMark (i : Fin 4) : Bool := i == 0

private def alternating (i : Fin 4) : Bool := i.val % 2 == 0

example : binaryQuery singletonMark (0, false) = (0, true) := rfl

example : longestSquare singletonMark = 2 := by decide

example : longestSquare alternating = 4 := by decide

example : longestSquare (fun _ : Fin 4 => false) = 4 := by decide
