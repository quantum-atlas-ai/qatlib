/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# An integer pivot certificate for the Hamming spike

At interpolation parameter a/b test the spectrum of the unit-field
matrix scaled by 2b, with integer shift e. The off-diagonal squares
are integers. Each check includes a sign and excludes a zero pivot.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

/-- A rational spectral test and the proposed positions of the negative pivots. -/
structure Test (n : ℕ) where
  /-- Numerator of the interpolation parameter. -/
  a : ℕ
  /-- Denominator of the interpolation parameter. -/
  b : ℕ
  /-- Energy shift after the matrix has been scaled by twice the denominator. -/
  e : ℕ
  /-- Expected negative pivots in zero-based order. -/
  negative : ℕ → Bool

/-- Two consecutive signed minors, with a check of all earlier pivot signs. -/
structure State where
  /-- Minor before the current one. -/
  previous : ℤ
  /-- Last minor in the computed prefix. -/
  current : ℤ
  /-- Whether the prefix has exactly the proposed signs. -/
  valid : Bool

namespace Test

variable {n : ℕ} (C : Test n)

/-- Diagonal entry at a weight including the extra cost in Eq. (32). -/
def diag (i : ℕ) : ℤ :=
  ((C.b:ℤ)-C.a)*n + 2*(C.a:ℤ)*(if i=n/4 then n else i : ℕ) - C.e

/-- Squared coupling from weight i-1 to i. At zero the value vanishes. -/
def square (i : ℕ) : ℤ := ((C.b:ℤ)-C.a)^2 * i * ((n:ℤ)+1-i)

/-- Compute one further minor without any divisions. -/
def advance (i : ℕ) (s : State) : State :=
  let z := C.diag i * s.current - C.square i * s.previous
  ⟨s.current,z,s.valid && if C.negative i then decide (z*s.current < 0)
    else decide (0 < z*s.current)⟩

/-- The running prefix starts with the empty determinant equal to one. -/
def run : ℕ → State
  | 0 => ⟨0,1,true⟩
  | t+1 => C.advance t (run t)

/-- All n+1 rows passed their sign checks. -/
def Accepted := (C.run (n+1)).valid = true

instance : Decidable C.Accepted := inferInstanceAs (Decidable ((C.run (n+1)).valid = true))

/-- Signed principal minor of order t in the recurrence. -/
def minor (t : ℕ) : ℤ := (C.run t).current

/-- The first pivot before scaling back to the physical units. -/
theorem first : C.minor 1 = C.diag 0 := by
  simp [minor,run,advance]

/-- Tridiagonal principal minor recurrence. -/
theorem step (i : ℕ) : C.minor (i+2) =
    C.diag (i+1) * C.minor (i+1) - C.square (i+1) * C.minor i := by
  simp only [minor,run,advance]

private theorem prefix_ok {i : ℕ} (h : C.Accepted) (hi : i ≤ n+1) :
    (C.run i).valid = true := by
  induction hi using Nat.decreasingInduction with
  | self => exact h
  | of_succ i _ ih =>
    rw [run,advance] at ih
    exact (Bool.and_eq_true _ _ |>.mp ih).1

/-- The sign of the product of consecutive minors at every row. -/
theorem sign (h : C.Accepted) (i : Fin (n+1)) :
    if C.negative i then C.minor (i.val+1) * C.minor i < 0
    else 0 < C.minor (i.val+1) * C.minor i := by
  have he := C.prefix_ok h (show i.val+1 ≤ n+1 from i.isLt)
  cases hi : C.negative i <;> simp [minor,run,advance,hi] at he ⊢ <;> exact he.2

end Test

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
