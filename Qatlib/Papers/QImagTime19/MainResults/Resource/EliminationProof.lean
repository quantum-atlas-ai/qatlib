/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Correctness of the dense solve, including zero pivots

The elimination step preserves consistency. Given any solution of
the reduced system, substitution recovers a solution of the original
system. The only divisions use coefficients which the scan proved
nonzero. The argument works for rectangular matrices as well.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination

open Matrix

variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n+1)) ℝ) (b : Fin m → ℝ) (k : Fin m)

private def reducedMatrix : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => A i j.succ - (A i 0 / A k 0) * A k j.succ

private def reducedTarget (A : Matrix (Fin m) (Fin (n+1)) ℝ) (b : Fin m → ℝ) (k : Fin m) :=
  fun i => b i - (A i 0 / A k 0) * b k

private theorem split (x : Fin (n+1) → ℝ) (i : Fin m) :
    (A *ᵥ x) i = A i 0 * x 0 + (tail A *ᵥ fun j => x j.succ) i := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rfl

private theorem row (y : Fin n → ℝ) (i : Fin m) :
    (reducedMatrix A k *ᵥ y) i =
      (tail A *ᵥ y) i - (A i 0 / A k 0) * (tail A *ᵥ y) k := by
  simp only [Matrix.mulVec, dotProduct, reducedMatrix, tail, Matrix.of_apply,
    sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

private theorem consistent (hk : A k 0 ≠ 0) {x : Fin (n+1) → ℝ} (h : A *ᵥ x = b) :
    reducedMatrix A k *ᵥ (fun j => x j.succ) = reducedTarget A b k := by
  subst b
  funext i
  rw [reducedTarget, row, split, split]
  field_simp
  ring

private theorem restore {y : Fin n → ℝ}
    (h : reducedMatrix A k *ᵥ y = reducedTarget A b k) :
    A *ᵥ (substitute A b k y).value = b := by
  funext i
  have hi := congrFun h i
  rw [row, reducedTarget] at hi
  rw [split]
  change A i 0 * ((b k - (tail A *ᵥ y) k) / A k 0) + (tail A *ᵥ y) i = b i
  rw [show A i 0 * ((b k - (tail A *ᵥ y) k) / A k 0) =
    A i 0 / A k 0 * (b k - (tail A *ᵥ y) k) by ring]
  linarith only [hi]

/-- For any consistent real system, the returned vector solves all
rows. A missing pivot simply skips the all-zero column. -/
theorem correct {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (h : ∃ x, A *ᵥ x = b) : A *ᵥ (solve A b).value = b := by
  induction n generalizing b with
  | zero =>
    obtain ⟨x,hx⟩ := h
    rw [Subsingleton.elim (solve A b).value x, hx]
  | succ n ih =>
    obtain ⟨x,hx⟩ := h
    rw [solve, Run.bind]
    cases hp : (pivot fun i => A i 0).value with
    | none =>
      have hz : ∀ i, A i 0 = 0 := missing hp
      have hy : tail A *ᵥ (fun j => x j.succ) = b := by
        funext i
        simpa only [split, hz, zero_mul, zero_add] using congrFun hx i
      have he := ih (A := tail A) ⟨_,hy⟩
      change A *ᵥ (Fin.cons 0 (solve (tail A) b).value) = b
      funext i
      rw [split]
      simpa only [Fin.cons_succ, Fin.cons_zero, mul_zero, zero_add] using congrFun he i
    | some k =>
      have hk : A k 0 ≠ 0 := found (a := fun i => A i 0) hp
      have he := consistent A b k hk hx
      exact restore A b k (ih (A := reducedMatrix A k) (b := reducedTarget A b k) ⟨_,he⟩)

end Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination
