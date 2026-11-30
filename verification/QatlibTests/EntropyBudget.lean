/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.LocalResampling.EntropyBudget
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Qatlib.Concepts.LocalResampling

example : Fintype.card (CappedHistory Bool 2) = 7 := by
  rw [card_cappedHistory, Fin.sum_univ_three]
  decide

example (T : ℕ) : cappedHistoryBits Bool T ≤ Real.log ((T : ℝ) + 1) / Real.log 2 + T := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simpa [hlog] using cappedHistoryBits_le Bool T
