/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SyncSets22.Coverage
import Mathlib.Tactic.NormNum

open Qatlib.Foundations.SyncWords.Model
open Qatlib.Papers.SyncSets22.Coverage

private def word : Fin 10 → Bool := fun i => i.val % 2 = 0

private theorem equalExample : EqualWindows word 0 2 4 := by
  refine ⟨by decide, by decide, fun k => ?_⟩
  have hk := k.isLt
  have h0 : k.val < 10 := by omega
  have h2 : 2 + k.val < 10 := by omega
  have hm : (2 + k.val) % 2 = k.val % 2 := by omega
  simp [symbol, word, h0, h2, hm]

example {A : Set ℕ} (sync : IsSynchronizing word 1 A) : Anchored A 0 2 4 := by
  rcases anchored_or_periodic sync equalExample (by decide) with anchored | ⟨short, _⟩
  · exact anchored
  · obtain ⟨p, hp, _, hpos, _, _⟩ := short
    omega

example : ShortPeriod (fun _ : Fin 8 => true) 0 3 := by
  refine ⟨1, by decide, by decide, by decide, by decide, fun k => ?_⟩
  have hk := k.isLt
  have h0 : k.val < 8 := by omega
  have h1 : k.val + 1 < 8 := by omega
  simp [symbol, h0, h1]

example : 10 ≤ 14 ∧ 14 + 10 ≤ 10 + (10 + 10 / 2 - 1) :=
  candidate_window_fits (m := 10) (start := 10) (candidate := 14) (by decide) (by decide)

example (n : ℝ) (hn : 0 ≤ n) :
    Real.sqrt (n / 4) * (3 * Real.sqrt 4) = 3 * Real.sqrt n :=
  mismatch_block_amplification n 4 3 hn (by norm_num)
