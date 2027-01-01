/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.Combine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Exact two-query Laurent certificates through six positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Certificate

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}


open Circle

theorem one : exactTIProgram 1 2 := by
  rw [two_iff]
  have he : joined (last 1) = last 1 := by
    ext i
    rw [Subsingleton.elim i (0 : Fin 1), joined_zero]
  rw [he]
  exact terminal_pos _

private def target2 (i : ℕ) : ℤ :=
  [2433600000000, 0].getD i 0

private def factor2 (i : ℕ) : ℤ :=
  [1559220, 0].getD i 0

theorem small_2 : exactTIProgram 2 2 := by
  refine build_two (a := target2) (v := factor2) (e := 0) (d := 2433600000000)
    (by decide) (by decide +kernel) ?_ ?_
  · decide +kernel
  · decide +kernel

private def target3 (i : ℕ) : ℤ :=
  [2433600000000, 405600000000, -405600000000].getD i 0

private def factor3 (i : ℕ) : ℤ :=
  [1499718, 329953, -270451].getD i 0

theorem small_3 : exactTIProgram 3 2 := by
  refine build_two (a := target3) (v := factor3) (e := 334451) (d := 2433600000000)
    (by decide) (by decide +kernel) ?_ ?_
  · decide +kernel
  · decide +kernel

private def target4 (i : ℕ) : ℤ :=
  [2433600000000, 608400000000, 0, -608400000000].getD i 0

private def factor4 (i : ℕ) : ℤ :=
  [1433586, 424390, 125634, -424390].getD i 0

theorem small_4 : exactTIProgram 4 2 := by
  refine build_two (a := target4) (v := factor4) (e := 437460) (d := 2433600000000)
    (by decide) (by decide +kernel) ?_ ?_
  · decide +kernel
  · decide +kernel

private def target5 (i : ℕ) : ℤ :=
  [2433600000000, 730080000000, 243360000000, -243360000000, -730080000000].getD i 0

private def factor5 (i : ℕ) : ℤ :=
  [1365846, 438302, 296243, -6645, -534526].getD i 0

theorem small_5 : exactTIProgram 5 2 := by
  refine build_two (a := target5) (v := factor5) (e := 323413) (d := 2433600000000)
    (by decide) (by decide +kernel) ?_ ?_
  · decide +kernel
  · decide +kernel

private def target6 (i : ℕ) : ℤ :=
  [2433600000000, 811200000000, 405600000000, 0, -405600000000,
   -811200000000].getD i 0

private def factor6 (i : ℕ) : ℤ :=
  [1284178, 401040, 393614, 230648, -118572,
   -631688].getD i 0

theorem small_6 : exactTIProgram 6 2 := by
  refine build_two (a := target6) (v := factor6) (e := 340180) (d := 2433600000000)
    (by decide) (by decide +kernel) ?_ ?_
  · decide +kernel
  · decide +kernel

/-- All positive sizes up to and including six have exact two-query words. -/
theorem small [NeZero n] (hn : n ≤ 6) : exactTIProgram n 2 := by
  have hl := NeZero.pos n
  interval_cases n
  · exact one
  · exact small_2
  · exact small_3
  · exact small_4
  · exact small_5
  · exact small_6

end Qatlib.Papers.OrderedInsert99.MainResults.Certificate
