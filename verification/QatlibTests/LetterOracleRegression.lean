/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.StringQuery.LetterOracle
import Mathlib.Algebra.Group.Fin.Basic

namespace QatlibTests.LetterOracleRegression

open Qatlib.Concepts.StringQuery.LetterOracle

private def word : Word (Fin 3) 3 := ![2, 0, 1]

example : readAt word 2 = some 1 := by decide
example : readAt word 3 = none := by decide
example : readAt (Fin.elim0 : Word (Fin 3) 0) 0 = none := by decide
example : answers (rotateWord 1 word) [0, 1, 2] = [0, 1, 2] := by decide
example : answers word [0, 2, 0] = [2, 1, 2] ∧ queryCount ([0, 2, 0] : List (Fin 3)) = 3 := by
  decide

example : queryPermutation word (0, 2) = (0, 1) := by decide
example : (queryPermutation word).symm (0, 1) = (0, 2) := by decide

example : queryPermutation (paddedOffset (G := Fin 3) id word) ((3 : Fin 4), 2) = (3, 2) := by
  decide

example : ValidPosition word (fun _ a => a = 1) (some 2) := by
  change word 2 = 1
  decide

example : ¬ ValidPosition word (fun _ a => a = 1) (some 1) := by
  change word 1 ≠ 1
  decide
example : ¬ ValidPosition word (fun _ a => a = 1) none := by
  exact fun h => h ⟨2, rfl⟩

example : ValidPosition word (fun i a => i = 2 ∧ a = 2) none := by
  intro ⟨i, hi, ha⟩
  rw [hi] at ha
  exact (by decide : word 2 ≠ 2) ha

end QatlibTests.LetterOracleRegression
