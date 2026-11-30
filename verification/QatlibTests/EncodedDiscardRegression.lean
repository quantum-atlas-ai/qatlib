/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.TensorRegisters.RegisterModel.EncodedDiscard
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Encoded Discard Operation Regression

Theorems check the encoded discard operation on literal matrices: the constructor consumes the raw joint matrix with its positivity and trace rather than the desired output, off-diagonal coordinates of retained factors survive, and discarding an empty factor yields the zero reduced matrix without fabricated normalization.
-/

set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.EncodedDiscardRegression
open Qatlib.Concepts.TensorRegisters.RegisterModel.EncodedDiscard
open scoped ComplexOrder

/-- Literal consumer takes the raw joint matrix, positivity and trace, rather than the desired output. -/
theorem density_literal {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {n m : ℕ} (a : A ≃ Fin n) (b : B ≃ Fin m)
    (M : Matrix (B × A) (B × A) ℂ) (hM : M.PosSemidef) (htrace : Matrix.trace M = 1) :
    (retained a b M).PosSemidef ∧ Matrix.trace (retained a b M) = 1 :=
  retained_density a b hM htrace

/-- The native output keeps both off-diagonal retained coordinates of a joint input. -/
theorem retained_off_diagonal (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    retained (Equiv.refl _) (Equiv.refl _) M 0 1 =
      M (0, 0) (0, 1) + M (1, 0) (1, 1) := by
  simp [retained_apply, Fin.sum_univ_two]

/-- An empty discarded factor has zero reduced matrix; no normalization is fabricated. -/
theorem empty_discarded (M : Matrix (Fin 0 × Fin 2) (Fin 0 × Fin 2) ℂ) :
    retained (Equiv.refl _) (Equiv.refl _) M = 0 := by
  ext i j
  simp [retained]

end QatlibTests.EncodedDiscardRegression
