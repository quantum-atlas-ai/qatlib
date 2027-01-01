/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterSupport.Expectation
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# Time labels for an observed prefix of imaginary-time evolution
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterWord

open Matrix Finset LocalSupport LocalFilter FilterScale
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Laws Weak Away)
open Qatlib.Papers.QImagTime19.MainResults.OrderedFilters (run ratio)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op Local mean overlap)

variable {N L : ℕ} {S : Finset (Fin N)} {s : Fin L → Finset (Fin N)}
  {H : Fin L → Op N} {A : Op N} {D : Finset (Option (Fin L))}
  {ψ : State (Bits N)} {τ : ℝ}

/-- All labels with an actual update, excluding the terminal readout. -/
def updates (L : ℕ) : Finset (Option (Fin L)) := univ.image some

theorem mem_update (i : Fin L) : some i ∈ updates L := by simp [updates]

theorem not_update (L : ℕ) : none ∉ updates L := by simp [updates]

/-- The same physical order as in the normalized Trotter sequence.
The observable at the very end is the distinguished unnumbered label. -/
def order (l : List (Fin L)) : List (Option (Fin L)) := l.map some ++ [none]

theorem distinct (L : ℕ) : (order (List.finRange L)).Nodup := by
  have h := (List.nodup_finRange L).map (f:=some) (Option.some_injective _)
  simp [order,List.nodup_append,h]

theorem complete (i : Option (Fin L)) : i ∈ order (List.finRange L) := by
  cases i with
  | none => simp [order]
  | some i => simp [order,List.mem_finRange]

/-- An observed region and the original physical supports. -/
def supports (S : Finset (Fin N)) (s : Fin L → Finset (Fin N)) :
    Option (Fin L) → Finset (Fin N)
  | none => S
  | some i => s i

/-- A forced update subtracts the identity action, while the
distinguished root inserts the desired observable. -/
def perturb (H : Fin L → Op N) (τ : ℝ) (A : Op N) :
    Option (Fin L) → Op N → Op N
  | none => fun X => A*X
  | some i => FilterSupport.change (filterOp (H i) τ)

/-- The readout is contractive, and every update is small. -/
def size (τ : ℝ) : Option (Fin L) → ℝ
  | none => 1
  | some _ => 6*|τ|

theorem nonneg (τ : ℝ) (i : Option (Fin L)) : 0 ≤ size τ i := by
  cases i <;> simp [size]

theorem local_action (hs : ∀ i, Supported (s i) (H i)) (ha : Supported S A)
    (τ : ℝ) (i : Option (Fin L)) : Local (supports S s i) (perturb H τ A i) := by
  cases i with
  | none => exact FilterSupport.local_test ha
  | some i => exact FilterSupport.local_change (supported_effect (hs i) τ).1

theorem additive (H : Fin L → Op N) (τ : ℝ) (A : Op N)
    (i : Option (Fin L)) (X Y : Op N) :
    perturb H τ A i (X+Y) = perturb H τ A i X + perturb H τ A i Y := by
  cases i
  · exact Matrix.mul_add _ _ _
  · simp only [perturb,FilterSupport.change,Matrix.mul_add,Matrix.add_mul]
    exact add_sub_add_comm _ _ _ _

end Qatlib.Papers.QImagTime19.MainResults.FilterWord
