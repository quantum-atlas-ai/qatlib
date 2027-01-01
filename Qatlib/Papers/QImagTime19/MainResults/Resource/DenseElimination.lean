/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A counted dense solver for consistent real systems

QITE fits can have singular Gram matrices. Eliminate one variable
at a time, retaining all rows, using the first available nonzero
pivot. An identically zero column is a free variable and is set to
zero. This is an exact arithmetic model. Scalar arithmetic and exact
zero tests cost one each. Indexing, copying, and bit complexity are
outside the count. Tables and recursive solutions are shared once
they have been evaluated.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination

open Matrix

/-- A result paired with its scalar operation count. -/
structure Run (X : Type) where
  value : X
  work : ℕ

variable {X Y : Type} {m n : ℕ}

/-- Keep an evaluated intermediate result for use in a later computation. -/
def Run.bind (x : Run X) (f : X → Run Y) : Run Y :=
  let r := f x.value
  ⟨r.value, x.work + r.work⟩

/-- Computing an array evaluates each of its entries once. -/
def tabulate {ι : Type} [Fintype ι] (f : ι → Run X) : Run (ι → X) :=
  ⟨fun i => (f i).value, ∑ i, (f i).work⟩

/-- Assemble a matrix from its independently evaluated entries. -/
def build {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → Run ℝ) :
    Run (Matrix ι κ ℝ) :=
  let rows := tabulate fun i => tabulate (f i)
  ⟨Matrix.of rows.value,rows.work⟩

/-- One multiplication followed by subtraction. -/
def reduceEntry (x r y : ℝ) : Run ℝ := ⟨x - r * y, 2⟩

/-- Count one product and one accumulation from zero per coordinate. -/
def dot {ι : Type} [Fintype ι] (x y : ι → ℝ) : Run ℝ :=
  (tabulate fun i => (⟨x i * y i, 1⟩ : Run ℝ)).bind fun z =>
    ⟨∑ i, z i, Fintype.card ι⟩

theorem dot_value {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    (dot x y).value = x ⬝ᵥ y := rfl

theorem dot_work {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    (dot x y).work = 2 * Fintype.card ι := by simp [dot, tabulate, Run.bind,two_mul]

/-- Deterministic scan from the first row to the last. -/
def pivot : {m : ℕ} → (Fin m → ℝ) → Run (Option (Fin m))
  | 0, _ => ⟨none, 0⟩
  | m+1, a =>
    if a 0 = 0 then
      let next := pivot (m := m) (fun i => a i.succ)
      ⟨next.value.map Fin.succ, 1 + next.work⟩
    else ⟨some 0, 1⟩

/-- The scan never performs more tests than there are rows. -/
theorem pivot_work (a : Fin m → ℝ) : (pivot a).work ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [pivot]
    split
    · exact le_trans (Nat.add_le_add_left (ih _) _) (Nat.add_comm 1 m).le
    · exact Nat.succ_le_succ (Nat.zero_le _)

/-- An absent pivot certifies a zero column. -/
theorem missing {a : Fin m → ℝ} (h : (pivot a).value = none) : ∀ i, a i = 0 := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    rw [pivot] at h
    split at h
    next h₀ =>
      have hn : (pivot (fun i : Fin m => a i.succ)).value = none := by simpa using h
      intro i
      exact Fin.cases h₀ (fun j => ih hn j) i
    next => contradiction

/-- Every pivot actually selected is nonzero. -/
theorem found {a : Fin m → ℝ} {i : Fin m} (h : (pivot a).value = some i) : a i ≠ 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [pivot] at h
    split at h
    next =>
      obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih hj
    next h₀ =>
      have hi : i = 0 := (Option.some.inj h).symm
      exact hi.symm ▸ h₀

/-- The coefficient vector remaining after omitting the first column. -/
def tail (A : Matrix (Fin m) (Fin (n+1)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => A i j.succ

/-- Solve for the first variable by substituting the computed tail. -/
def substitute (A : Matrix (Fin m) (Fin (n+1)) ℝ) (b : Fin m → ℝ)
    (k : Fin m) (y : Fin n → ℝ) : Run (Fin (n+1) → ℝ) :=
  (dot (tail A k) y).bind fun d => ⟨Fin.cons ((b k - d) / A k 0) y, 2⟩

/-- Forward elimination with row multipliers computed once, followed
by back substitution. No inverse of the original matrix is required. -/
def solve : {n : ℕ} → Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → Run (Fin n → ℝ)
  | 0, _, _ => ⟨Fin.elim0,0⟩
  | n+1, A, b =>
    (pivot (fun i => A i 0)).bind fun
    | none => (solve (tail A) b).bind fun y => ⟨Fin.cons 0 y,0⟩
    | some k =>
      (tabulate fun i => (⟨A i 0 / A k 0,1⟩ : Run ℝ)).bind fun r =>
      (build fun i (j : Fin n) => reduceEntry (A i j.succ) (r i) (A k j.succ)).bind fun C =>
      (tabulate fun i => reduceEntry (b i) (r i) (b k)).bind fun c =>
      (solve C c).bind (substitute A b k)

end Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination
