/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinTable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Computing an intercalate by choosing the other row

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {T : Table A}

/-- The candidate second row determines the other column and symbol.
The equality tests the diagonally opposite corner. -/
def test (T : Table A) (a b r : A) :=
  r ≠ a ∧ T.entry r (T.row a (T.entry r b)) = T.entry a b

/-- Three explicit equations for the three additional cells. -/
theorem corners (T : Table A) (a b : A) (y : Fin 3 → A) :
    (∀ i, (board T).valid (splice (atCell T a b) y i)) ↔
    y 2 = T.entry a (y 1) ∧ y 2 = T.entry (y 0) b ∧ T.entry a b = T.entry (y 0) (y 1) := by
  constructor
  · exact fun h => ⟨h 0,h 1,h 2⟩
  · rintro ⟨h₀,h₁,h₂⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

/-- Recover the alternative column by inverting the original row. -/
theorem column_eq {a b : A} {y : Fin 3 → A}
    (h : alternative (board T) (atCell T a b) y) :
    T.row a (T.entry (y 0) b) = y 1 := by
  obtain ⟨h₀,h₁,_⟩ := (corners T a b y).mp h.2
  rw [← h₁,h₀,T.find_row]

/-- A passing row test gives four distinct cells. -/
theorem tested {a b r : A} (h : test T a b r) :
    alternative (board T) (atCell T a b) ![r,T.row a (T.entry r b),T.entry r b] := by
  have he : T.entry r b ≠ T.entry a b := by
    intro e
    exact h.1 (by simpa only [T.find_col] using congrArg (T.col b) e)
  constructor
  · intro i
    fin_cases i
    · exact h.1
    · change T.row a (T.entry r b) ≠ b
      intro e
      exact he ((T.read_row _ _).symm.trans (congrArg (T.entry a) e))
    · exact he
  · exact (corners T _ _ _).mpr ⟨(T.read_row a _).symm,rfl,h.2.symm⟩

/-- Subsquare enumeration over just the second row. -/
def row_test (T : Table A) (a b : A) :
    {y // alternative (board T) (atCell T a b) y} ≃ {r // test T a b r} where
  toFun y := ⟨y.val 0,y.property.1 0,by
    rw [column_eq y.property]
    exact ((corners T a b y.val).mp y.property.2).2.2.symm⟩
  invFun r := ⟨_,tested r.property⟩
  left_inv y := Subtype.ext (triple_ext rfl (column_eq y.property)
    ((corners T a b y.val).mp y.property.2).2.1.symm)
  right_inv _ := rfl

/-- Score formula directly in the original table. -/
theorem table_score (T : Table A) (a b : A) :
    score (board T) (atCell T a b) = Nat.card {r // test T a b r} :=
  Nat.card_congr (row_test T a b)

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
