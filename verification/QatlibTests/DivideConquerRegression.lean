/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumDC23.Recurrence
import Mathlib.Tactic.NormNum

open Qatlib.Foundations.RevWorkspace.Clean
open Qatlib.Papers.QuantumDC23.Recurrence

private def addInput : ℤ × ℤ ≃ ℤ × ℤ where
  toFun := fun (i, w) => (i, w + i)
  invFun := fun (i, w) => (i, w - i)
  left_inv := by rintro ⟨i, w⟩; simp
  right_inv := by rintro ⟨i, w⟩; simp

private def copyInput := computeCopyUncompute 0 addInput Prod.snd

example : copyInput.run (3, 10, 0) = (3, 13, 0) := by decide

example : copyInput.run (3, 10, 7) = (3, 20, 7) := by decide

example : ((copyInput.then copyInput).inFrame true).run
    (3, 10, 0, true) = (3, 16, 0, true) := by decide

example : 10 + workspace 2 (fun depth => depth + 3) 3 = 24 := by decide

example : 2 * Real.sqrt 128 < (128 : ℝ) ^ (2 / 3 : ℝ) :=
  blds_scale (by norm_num) (by norm_num)

private def prices (i : Fin 4) : ℤ :=
  if i = 0 then 4 else if i = 1 then 2 else if i = 2 then 9 else 5

example (i j : Fin 4) (hi : i.val < 2) (hj : 2 ≤ j.val) :
    prices j - prices i ≤ 7 := by
  have optimum := cross_trade_optimal prices 2 (buy := 1) (sell := 2)
    (by decide) (by decide) (by decide) (by decide)
  exact optimum.2 i j hi hj
