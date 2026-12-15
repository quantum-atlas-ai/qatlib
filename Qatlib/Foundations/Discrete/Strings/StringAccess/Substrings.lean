/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Random-access words and matching substrings

A word with `n` symbols exposes only addresses in `Fin n`. A substring start
can also be the endpoint `n`, where the only fitting length is zero. Matching
substrings compare each symbol at the same relative offset. The longest
common extension is a finite maximum, and decreasing a matching length
keeps the same substring starts.
-/

namespace Qatlib.Foundations.StringAccess.Substrings

/-- The random-access input at a fixed length. -/
abbrev Word (α : Type*) (n : ℕ) := Fin n → α

/-- A suffix start includes the position of the empty suffix. -/
abbrev Start (n : ℕ) := Fin (n + 1)

variable {α : Type*} {n m : ℕ}

/-- An addressed symbol read returns absence beyond the word. -/
def symbol (w : Word α n) (i : ℕ) : Option α :=
  if hi : i < n then some (w ⟨i, hi⟩) else none

/-- A valid substring's relative index becomes a legal input address. -/
def substring (w : Word α n) (i : Start n) (d : ℕ) (h : i.val + d ≤ n) : Word α d :=
  fun k => w ⟨i.val + k.val, by have hk := k.isLt; omega⟩

/-- The two suffixes agree for `d` symbols, all within their input bounds. -/
def MatchAt (A : Word α n) (B : Word α m) (i : Start n) (j : Start m) (d : ℕ) : Prop :=
  i.val + d ≤ n ∧ j.val + d ≤ m ∧
    ∀ k : Fin d, symbol A (i.val + k.val) = symbol B (j.val + k.val)

instance instMatchAtDecidable [DecidableEq α] (A : Word α n) (B : Word α m)
    (i : Start n) (j : Start m) (d : ℕ) : Decidable (MatchAt A B i j d) := by
  unfold MatchAt
  infer_instance

/-- On valid substrings, the bounded match predicate is equality of the two extracted words. -/
theorem matchAt_iff_substring (A : Word α n) (B : Word α m) (i : Start n) (j : Start m)
    (d : ℕ) (hi : i.val + d ≤ n) (hj : j.val + d ≤ m) :
    MatchAt A B i j d ↔ substring A i d hi = substring B j d hj := by
  have hA (k : Fin d) : i.val + k.val < n := by have hk := k.isLt; omega
  have hB (k : Fin d) : j.val + k.val < m := by have hk := k.isLt; omega
  constructor
  · intro h
    funext k
    simpa [symbol, hA k, hB k, substring] using h.2.2 k
  · intro h
    refine ⟨hi, hj, fun k => ?_⟩
    simpa [symbol, hA k, hB k, substring] using congrFun h k

/-- The empty prefix matches at every valid pair of starts. -/
theorem matchAt_zero (A : Word α n) (B : Word α m) (i : Start n) (j : Start m) :
    MatchAt A B i j 0 := by
  refine ⟨?_, ?_, fun k => k.elim0⟩
  · have hi := i.isLt
    omega
  · have hj := j.isLt
    omega

/-- A valid prefix match remains valid at any smaller length. -/
theorem matchAt_mono (A : Word α n) (B : Word α m) (i : Start n) (j : Start m)
    {d e : ℕ} (hde : d ≤ e) (he : MatchAt A B i j e) : MatchAt A B i j d :=
  ⟨(Nat.add_le_add_left hde _).trans he.1, (Nat.add_le_add_left hde _).trans he.2.1,
    fun k => he.2.2 ⟨k.val, k.isLt.trans_le hde⟩⟩

/-- The maximum fitting common extension length at two fixed starts. -/
def lce [DecidableEq α] (A : Word α n) (B : Word α m) (i : Start n) (j : Start m) : ℕ :=
  Nat.findGreatest (MatchAt A B i j) (min (n - i.val) (m - j.val))

/-- Matching at the two starts is equivalent to staying within their longest common extension. -/
theorem matchAt_iff_le_lce [DecidableEq α] (A : Word α n) (B : Word α m) (i : Start n)
    (j : Start m) (d : ℕ) : MatchAt A B i j d ↔ d ≤ lce A B i j := by
  constructor
  · intro h
    have hc : d ≤ min (n - i.val) (m - j.val) := le_min (by have := h.1; omega)
      (by have := h.2.1; omega)
    exact Nat.le_findGreatest hc h
  · intro h
    exact matchAt_mono A B i j h (Nat.findGreatest_spec (Nat.zero_le _) (matchAt_zero A B i j))

end Qatlib.Foundations.StringAccess.Substrings
