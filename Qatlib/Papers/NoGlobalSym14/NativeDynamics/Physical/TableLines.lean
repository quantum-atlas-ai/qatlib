/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.TableScore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Indexing all rows, columns and symbol classes of a table

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {T : Table A}

/-- Explicit row and column of the z-th cell of the requested class. -/
def position (T : Table A) (i : Fin 3) (a z : A) : A × A :=
  if i = 0 then (a,z) else if i = 1 then (z,a) else (z,T.row z a)

/-- Run across columns in the first class and across rows in the other two. -/
def across (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

/-- The free coordinate is different from the fixed one. -/
theorem across_ne : ∀ i, i ≠ across i := by decide

/-- The requested position lies on the specified line. -/
theorem position_placed (T : Table A) (i : Fin 3) (a z : A) :
    let p := position T i a z
    atCell T p.1 p.2 i = a ∧ atCell T p.1 p.2 (across i) = z := by
  fin_cases i
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨T.read_row z a,rfl⟩

/-- A direct parametrization of all three kinds of line. -/
def byPosition (T : Table A) (i : Fin 3) (a : A) : A ≃ Line (board T) i a where
  toFun z := ⟨⟨atCell T (position T i a z).1 (position T i a z).2,rfl⟩,
    (position_placed T i a z).1⟩
  invFun x := x.val.val (across i)
  left_inv z := (position_placed T i a z).2
  right_inv x := Subtype.ext (determine (across_ne i)
    ((position_placed T i a _).1.trans x.property.symm) (position_placed T i a _).2)

/-- Count the occurrences of a score on a table line, with the
table of scores supplied separately for reuse across the three axes. -/
theorem table_hist {s : A → A → ℕ}
    (hs : ∀ r c, score (board T) (atCell T r c) = s r c)
    (i : Fin 3) (a : A) (d : ℕ) :
    hist (board T) i a d =
      Nat.card {z // s (position T i a z).1 (position T i a z).2 = d} := by
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (byPosition T i a)
  intro z
  let p := position T i a z
  change s p.1 p.2 = d ↔ score (board T) (atCell T p.1 p.2) = d
  rw [hs]

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
