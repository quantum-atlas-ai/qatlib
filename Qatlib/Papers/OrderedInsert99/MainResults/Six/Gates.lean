/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Impulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact real first columns and their cyclic orthogonality
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}



/-- The exact real first column of the first query-independent gate. -/
def first (v : Vec) : Column :=
  fun i => impulse 1 i / 2 + (sqrt 6/4) * diff (minus v) i

/-- The exact real first column of the second query-independent gate. -/
def second (v : Vec) : Column :=
  fun i => impulse (-1) i / 2 + (1/2) * plus v (-i)

theorem diff_odd (v : Vec) (i : Z) : diff (minus v) (i+6) = -diff (minus v) i := by
  rw [diff, diff, show i+6-1 = i-1+6 by abel, minus_half, minus_half]
  ring

theorem first_cancel (v : Vec) (i : Z) : corr (impulse 1) (diff (minus v)) i = 0 := by
  rw [impulse_corr, diff_odd]
  ring

theorem second_cancel (v : Vec) (i : Z) :
    corr (impulse (-1)) (fun j => plus v (-j)) i = 0 := by
  have h : ∀ p : Z, -(p+6) = -p+6 := by decide +kernel
  rw [impulse_corr, h, plus_half]
  ring

theorem identity (t : Z) :
    impulse 1 t/2 + impulse (-1) t/2 = if t = 0 then 1 else 0 := by
  unfold impulse
  split_ifs <;> norm_num

theorem first_corr (v : Vec) (hv : Valid v) (t : Z) :
    corr (first v) (first v) t = if t = 0 then 1 else 0 := by
  have hs : sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  unfold first
  rw [mixed (diff (minus v)), impulse_corr, impulse_even, delta_shape v hv,
    first_cancel, symmetric _ (impulse 1), first_cancel, ← identity, div_pow, hs]
  ring

theorem second_corr (v : Vec) (hv : Valid v) (t : Z) :
    corr (second v) (second v) t = if t = 0 then 1 else 0 := by
  unfold second
  rw [mixed (fun i => plus v (-i)), impulse_corr, impulse_odd, backwards,
    (shape v hv t).1, second_cancel, symmetric _ (impulse (-1)), second_cancel, ← identity]
  ring

end Qatlib.Papers.OrderedInsert99.MainResults.Six
