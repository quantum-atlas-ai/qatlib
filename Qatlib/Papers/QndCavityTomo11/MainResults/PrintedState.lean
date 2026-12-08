/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Positivity of the two-qubit example in arXiv:1009.4252v1

Equation (33) gives a four-by-four matrix in the computational basis.
Its displayed entries admit a vector with a negative quadratic form.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.QndCavityTomo11.MainResults

open scoped ComplexOrder
open Matrix

/-- The displayed two-qubit matrix in Eq. (33), with its printed decimal entries. -/
noncomputable def printedTwoQubitState : Matrix (Fin 4) (Fin 4) ℂ :=
  !![⟨1 / 10, 0⟩, ⟨313 / 10000, -313 / 10000⟩, ⟨3 / 20, -3 / 20⟩, ⟨0, -1 / 8⟩;
     ⟨313 / 10000, 313 / 10000⟩, ⟨1 / 5, 0⟩, ⟨1 / 8, 0⟩, ⟨-3 / 20, 3 / 20⟩;
     ⟨3 / 20, 3 / 20⟩, ⟨1 / 8, 0⟩, ⟨3 / 10, 0⟩, ⟨-313 / 10000, 313 / 10000⟩;
     ⟨0, 1 / 8⟩, ⟨-3 / 20, -3 / 20⟩, ⟨-313 / 10000, -313 / 10000⟩, ⟨2 / 5, 0⟩]

/-- Equation (33) cannot be a density operator because its principal submatrix on
the first and third basis elements has a negative quadratic form. -/
theorem printed_two_qubit_state_not_posSemidef : ¬ printedTwoQubitState.PosSemidef := by
  intro h
  let reduced : Matrix (Fin 2) (Fin 2) ℂ :=
    !![⟨1 / 10, 0⟩, ⟨3 / 20, -3 / 20⟩; ⟨3 / 20, 3 / 20⟩, ⟨3 / 10, 0⟩]
  have hM : printedTwoQubitState.submatrix
      (![0, 2] : Fin 2 → Fin 4) (![0, 2] : Fin 2 → Fin 4) = reduced := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hp : reduced.PosSemidef := hM ▸ h.submatrix (![0, 2] : Fin 2 → Fin 4)
  have hq := (Complex.nonneg_iff.mp
    (hp.dotProduct_mulVec_nonneg (![⟨-3, 3⟩, ⟨2, 0⟩] : Fin 2 → ℂ))).1
  have hform : (star (![⟨-3, 3⟩, ⟨2, 0⟩] : Fin 2 → ℂ) ⬝ᵥ
      (reduced *ᵥ ![⟨-3, 3⟩, ⟨2, 0⟩])).re = -(3 / 5 : ℝ) := by
    simp only [reduced, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im]
    norm_num
  rw [hform] at hq
  norm_num at hq

end Qatlib.Papers.QndCavityTomo11.MainResults
