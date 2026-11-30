/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

/-!
# Binary Kikuchi basis and sparse access

[FontanaEtAl2025EndToEnd], Sections 1.4 and 2. The column scan works directly
with observed coordinates and preserves the fixed Hamming-weight sector.
-/

@[expose] public section

namespace Qatlib.Concepts.BinaryKikuchi.SparseAccess

/-- A register encoding a subset of the tensor coordinates. -/
abbrev Bits (n : Nat) := Fin n → Bool

/-- Coordinatewise symmetric difference of two binary masks. -/
def maskXor {n : Nat} (a b : Bits n) : Bits n := fun i => xor (a i) (b i)

/-- Hamming weight of an occupation mask. -/
def weight {n : Nat} (a : Bits n) : Nat := (Finset.univ.filter fun i => a i = true).card

/-- Fixed Hamming-weight sector of the binary register. -/
abbrev Sector (n level : Nat) := {a : Bits n // weight a = level}

/-- An observed tensor coordinate with its real coefficient. -/
structure Observation (n : Nat) where
  mask : Bits n
  coefficient : ℝ

/-- Toggle exactly the observed coordinates to propose a neighboring row. -/
def candidate {n : Nat} (column : Bits n) (entry : Observation n) : Bits n :=
  maskXor column entry.mask

/-- The observation that links two basis vectors is recovered by their symmetric difference. -/
theorem maskXor_candidate {n : Nat} (column : Bits n) (entry : Observation n) :
    maskXor column (candidate column entry) = entry.mask := by
  funext i
  change xor (column i) (xor (column i) (entry.mask i)) = entry.mask i
  cases column i <;> cases entry.mask i <;> rfl

/-- The oracle emits a valid row with its coefficient precisely when its weight is preserved. -/
def sparseStep {n level : Nat} (column : Sector n level) (entry : Observation n) :
    Option (Sector n level × ℝ) :=
  if h : weight (candidate column.val entry) = level then
    some (⟨candidate column.val entry, h⟩, entry.coefficient)
  else none

/-- A valid sparse-oracle response identifies the input tensor coordinate by XOR. -/
theorem sparseStep_correct {n level : Nat} (column : Sector n level) (entry : Observation n)
    (row : Sector n level) (value : ℝ) (hit : sparseStep column entry = some (row, value)) :
    maskXor column.val row.val = entry.mask ∧ value = entry.coefficient := by
  unfold sparseStep at hit
  split at hit
  · have pairEq := Option.some.inj hit
    have hrow := congrArg (fun p : Sector n level × ℝ => p.1.val) pairEq
    exact ⟨hrow ▸ maskXor_candidate column.val entry,
      (congrArg Prod.snd pairEq).symm⟩
  · contradiction

/-- Entries of the sparse Kikuchi matrix, with additive coefficients for repeated masks. -/
def kikuchiEntry {n level m : Nat} (data : Fin m → Observation n)
    (row column : Sector n level) : ℝ :=
  ∑ j, if maskXor column.val row.val = (data j).mask then (data j).coefficient else 0

/-- Swapping row and column preserves each matrix entry. -/
theorem kikuchiEntry_symmetric {n level m : Nat} (data : Fin m → Observation n)
    (row column : Sector n level) : kikuchiEntry data row column = kikuchiEntry data column row := by
  have comm : maskXor column.val row.val = maskXor row.val column.val := by
    funext i
    change xor (column.val i) (row.val i) = xor (row.val i) (column.val i)
    cases column.val i <;> cases row.val i <;> rfl
  simp [kikuchiEntry, comm]

end Qatlib.Concepts.BinaryKikuchi.SparseAccess
