/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Complex.Basic

import Lean.Elab.Tactic.Omega

/-!
# Lower shifts from a cyclic register

The comparator in [LowSu2024QEigenProc], Lemma 14 flips an ancilla on the
upper half of the doubled register. Its zero-ancilla corner projects onto the
lower half. The resulting two-sided compression of a cyclic translation gives
the zero-padded power of the nilpotent lower shift. This is an exact matrix
identity, with no gate count or history-state preparation claim.

[arXiv:2401.06240v3](https://arxiv.org/abs/2401.06240v3)
-/

@[expose] public section

open Matrix

namespace Qatlib.Papers.QEigenProc24.MainResults.ShiftCompression

/-- The nilpotent lower shift sends column `k` to row `k+1` if that row exists. -/
def lowerShift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k ↦ if i.val = k.val + 1 then 1 else 0

/-- The comparison permutation flips the flag precisely in the upper half. -/
def overflowComparator (n : ℕ) : Equiv.Perm (Fin (2 * n) × Bool) where
  toFun x := (x.1, if x.1.val < n then x.2 else !x.2)
  invFun x := (x.1, if x.1.val < n then x.2 else !x.2)
  left_inv x := by by_cases h : x.1.val < n <;> simp [h]
  right_inv x := by by_cases h : x.1.val < n <;> simp [h]

/-- The zero-flag corner of the comparison permutation matrix. -/
def comparatorCorner (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (overflowComparator n).permMatrix ℂ |>.submatrix (fun i ↦ (i, false)) (fun i ↦ (i, false))

/-- The cyclic translation by `j` in the doubled register. -/
def cyclicTranslation (n j : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun i k ↦ if i.val = (k.val + j) % (2 * n) then 1 else 0

/-- Projecting the flag onto zero selects precisely the first half of the register. -/
theorem comparator_corner_eq_projection (n : ℕ) :
    comparatorCorner n = diagonal (fun i ↦ if i.val < n then 1 else 0) := by
  ext i k
  rw [comparatorCorner, Matrix.submatrix_apply]
  change ((overflowComparator n).toPEquiv.toMatrix : Matrix _ _ ℂ) (i, false) (k, false) = _
  rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.diagonal_apply]
  simp only [Option.mem_def, Option.some.injEq]
  by_cases h : i = k
  · subst k
    by_cases hi : i.val < n <;> simp [overflowComparator, hi]
  · simp [overflowComparator, h]

/-- A lower-shift power moves a basis index by its exponent, with no wraparound. -/
private theorem lower_shift_pow_apply (n j : ℕ) (i k : Fin n) :
    (lowerShift n ^ j) i k = if i.val = k.val + j then 1 else 0 := by
  induction j generalizing i k with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hk : k.val + 1 < n
    · let l : Fin n := ⟨k.val + 1, hk⟩
      rw [Finset.sum_eq_single l]
      · rw [ih]
        simp [lowerShift, l, Nat.add_assoc, Nat.add_comm 1 j]
      · intro b _ hb
        have hne : b.val ≠ k.val + 1 := fun h ↦ hb (Fin.ext h)
        simp [lowerShift, hne]
      · simp
    · have hne (b : Fin n) : b.val ≠ k.val + 1 := by have := b.isLt; omega
      have hi : i.val ≠ k.val + (j + 1) := by have := i.isLt; omega
      simp [lowerShift, hne, hi]

/-- The two zero-flag corners compress the doubled cyclic translation to the
lower-shift power in the leading block, with zero entries outside that block.
The exponent is strictly smaller than the original register size. -/
theorem lower_shift_power_eq_cyclic_compression (n j : ℕ) (hj : j < n)
    (i k : Fin (2 * n)) :
    (comparatorCorner n * cyclicTranslation n j * comparatorCorner n) i k =
      if hi : i.val < n then
        if hk : k.val < n then (lowerShift n ^ j) ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0
      else 0 := by
  rw [comparator_corner_eq_projection, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i.val < n
  · by_cases hk : k.val < n
    · have hnowrap : k.val + j < 2 * n := by omega
      simp [hi, hk, cyclicTranslation, Nat.mod_eq_of_lt hnowrap, lower_shift_pow_apply]
    · simp [hi, hk]
  · simp [hi]

end Qatlib.Papers.QEigenProc24.MainResults.ShiftCompression
