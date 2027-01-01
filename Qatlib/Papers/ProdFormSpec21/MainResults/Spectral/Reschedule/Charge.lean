/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting both ends of every ordered pair with nonnegative weights

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

/-- The total charge on the first endpoints in a rectangular comparison. -/
def charge (sites : τ → Finset (Fin N)) (f : τ → ℝ) (us vs : List τ) :=
  (us.map fun a => (overlapCount sites a vs : ℝ) * f a).sum

/-- First endpoints can be counted one row at a time. -/
theorem first_total (sites : τ → Finset (Fin N)) (f : τ → ℝ) (us vs : List τ) :
    ((across sites us vs).map fun p => f p.1).sum = charge sites f us vs := by
  have aux (a : τ) : ((row sites a vs).map fun p => f p.1).sum =
      (overlapCount sites a vs : ℝ) * f a := by
    induction vs with
    | nil => simp [row, overlapCount]
    | cons b vs ih =>
      by_cases h : Disjoint (sites a) (sites b)
      · simp [row, overlapCount, h, ih]
      simp [row, overlapCount, h, ih, add_mul]
  induction us with
  | nil => rfl
  | cons a us ih =>
    change ((row sites a vs ++ across sites us vs).map fun p => f p.1).sum = _
    rw [List.map_append, List.sum_append, aux, ih]
    rfl

/-- Adding a source term counts all its second endpoints with their own costs. -/
theorem second_row (sites : τ → Finset (Fin N)) (f : τ → ℝ) (a : τ) (us vs : List τ) :
    ((row sites a vs).map fun p => f p.2).sum + charge sites f vs us =
      charge sites f vs (a :: us) := by
  induction vs with
  | nil => simp [row, charge]
  | cons b vs ih =>
    unfold charge at ih ⊢
    by_cases h : Disjoint (sites a) (sites b)
    · simp only [row, h, ite_true, List.map_cons, List.sum_cons, overlapCount, h.symm,
        zero_add] at ih ⊢
      linarith
    have hn : ¬ Disjoint (sites b) (sites a) := fun q => h q.symm
    simp only [row, h, ite_false, List.map_cons, List.sum_cons, overlapCount, hn,
      Nat.cast_add, Nat.cast_one, add_mul] at ih ⊢
    linarith

/-- Second endpoints count exactly the first endpoints in the transposed rectangle. -/
theorem second_total (sites : τ → Finset (Fin N)) (f : τ → ℝ) (us vs : List τ) :
    ((across sites us vs).map fun p => f p.2).sum = charge sites f vs us := by
  induction us with
  | nil =>
    induction vs with
    | nil => rfl
    | cons a vs ih =>
      simp only [charge, across, List.flatMap_nil, List.map_nil, List.map_cons,
        List.sum_nil, List.sum_cons, overlapCount, Nat.cast_zero, zero_mul, zero_add] at ih ⊢
      exact ih
  | cons a us ih =>
    change ((row sites a vs ++ across sites us vs).map fun p => f p.2).sum = _
    rw [List.map_append, List.sum_append, ih, second_row]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
