/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.MemoryKernel.TransferTensorSim
import Mathlib.Tactic.NormNum

namespace QatlibTests.TransferTensorSim

open Qatlib.Concepts.MemoryKernel.TransferTensorSim

private noncomputable def maps : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | _ => 1 / 2

private noncomputable def kernel : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 4
  | _ => 0

example : transferTensor maps 1 = 1 / 4 := by
  norm_num [transferTensor.eq_2, transferTensor.eq_1, maps]

example : propagate (truncate kernel 1) 1 1 = propagate kernel 1 1 :=
  trajectory_eq_through_order (propagate_isTrajectory _ _) (propagate_isTrajectory _ _) (by decide)

example : propagate kernel 1 2 - propagate (truncate kernel 1) 1 2 = 1 / 4 := by
  have stepTwo (K : ℕ → ℝ) :
      propagate K 1 2 = K 0 * propagate K 1 1 + K 1 * propagate K 1 0 := by
    rw [propagate.eq_2 _ _ 1]
    exact Fin.sum_univ_two (fun j : Fin 2 => K j * propagate K 1 (1 - j))
  rw [stepTwo, stepTwo]
  norm_num [propagate.eq_1, propagate.eq_2 _ _ 0, truncate, kernel]

example : amplification (1 / 2) 3 = 7 / 4 := by
  norm_num [amplification]

example (n : ℕ) : amplification (1 / 2) n ≤ 2 := by
  have h := amplification_le_inverse (q := 1 / 2) (by norm_num) (by norm_num) n
  norm_num at h
  exact h

end QatlibTests.TransferTensorSim
