/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Intercalate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Verifying a finite Latin table by its two inverse lookups

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

/-- Multiplication table and inverse lookups on rows and columns. -/
structure Table (A : Type) where
  entry : A → A → A
  row : A → A → A
  col : A → A → A
  read_row : ∀ a c, entry a (row a c) = c
  read_col : ∀ b c, entry (col b c) b = c
  find_row : ∀ a b, row a (entry a b) = b
  find_col : ∀ a b, col b (entry a b) = a

variable {A : Type} (T : Table A)

/-- The triple at a given table position. -/
def atCell (a b : A) : Fin 3 → A := ![a,b,T.entry a b]

/-- Two triples agree if their entries agree in order. -/
theorem triple_ext {x y : Fin 3 → A} (hx : x 0 = y 0) (hy : x 1 = y 1)
    (hz : x 2 = y 2) : x = y := by
  funext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- A cell is the graph of the table function. -/
def IsEntry (x : Fin 3 → A) := x 2 = T.entry (x 0) (x 1)

/-- Existence and uniqueness when the row and column are given. -/
theorem rc (a b : A) : ∃! x, IsEntry T x ∧ x 0 = a ∧ x 1 = b := by
  refine ⟨atCell T a b,⟨rfl,rfl,rfl⟩,?_⟩
  rintro x ⟨h,ha,hb⟩
  exact triple_ext ha hb (h.trans (congrArg₂ T.entry ha hb))

/-- Existence and uniqueness when the row and symbol are given. -/
theorem rs (a c : A) : ∃! x, IsEntry T x ∧ x 0 = a ∧ x 2 = c := by
  refine ⟨atCell T a (T.row a c),⟨rfl,rfl,T.read_row a c⟩,?_⟩
  rintro x ⟨h,ha,hc⟩
  apply triple_ext ha _ (hc.trans (T.read_row a c).symm)
  change x 1 = T.row a c
  rw [← ha,← hc,show x 2 = _ from h,T.find_row]

/-- Existence and uniqueness when the column and symbol are given. -/
theorem cs (b c : A) : ∃! x, IsEntry T x ∧ x 1 = b ∧ x 2 = c := by
  refine ⟨atCell T (T.col b c) b,⟨rfl,rfl,T.read_col b c⟩,?_⟩
  rintro x ⟨h,hb,hc⟩
  apply triple_ext _ hb (hc.trans (T.read_col b c).symm)
  change x 0 = T.col b c
  rw [← hb,← hc,show x 2 = _ from h,T.find_col]

/-- Inverse lookups certify the full symmetric Latin condition. -/
def board : Board A where
  valid := IsEntry T
  fill := by
    intro i j h a b
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact rc T a b
    · exact rs T a b
    · simpa only [and_comm (a := _ = b) (b := _ = a)] using! rc T b a
    · exact (h rfl).elim
    · exact cs T a b
    · simpa only [and_comm (a := _ = b) (b := _ = a)] using! rs T b a
    · simpa only [and_comm (a := _ = b) (b := _ = a)] using! cs T b a
    · exact (h rfl).elim

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
