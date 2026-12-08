/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AffineHSP02.MainResults.ColumnBorn

@[expose] public section

/-!
# Removing the coset displacement by a Fourier row measurement

The left coset action in [MooreEtAl2002], §§2–3, multiplies the
representation block on the left. Fixing the row removes its contribution
from the relative phases in the remaining column index.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.AffineHSP02.MainResults

namespace Qatlib.Papers.AffineHSP02.MainResults

/-- Each row of the actual shifted block is the conjugate phase vector
times a coefficient depending on the observed row and the coset. -/
theorem informative_row_factors {p q : ℕ} [NeZero p] [NeZero q]
    (k b : ℕ) (x : ZMod q → ZMod p) (row : ZMod q ≃ ZMod q)
    (shift : ZMod q → ZMod p) (s t : ZMod q) :
    informativeBlock k b x row shift s t =
      ((Real.sqrt ((q : ℝ) / p) : ℂ) * ZMod.stdAddChar (shift s) *
        (q : ℂ)⁻¹ * phaseVec k b x (row s)) * phaseVecInv k b x t := by
  simp only [informativeBlock, proj, Matrix.smul_apply, smul_eq_mul, projNum_eq_mul]
  ring

/-- The (q)-dimensional representation of a nonzero translation can
change the relative amplitudes within a fixed column, already at (p=3). -/
theorem translation_column_not_constant :
    informativeBlock (p := 3) (q := 2) 1 0
        (fun s => if s = 0 then 1 else 2) (Equiv.refl _) (fun s => if s = 0 then 1 else 2) 0 0 ≠
      informativeBlock (p := 3) (q := 2) 1 0
        (fun s => if s = 0 then 1 else 2) (Equiv.refl _) (fun s => if s = 0 then 1 else 2) 1 0 := by
  rw [informative_row_factors, informative_row_factors]
  simp only [phaseVec, phaseVecInv, Nat.cast_zero, mul_zero, neg_zero, AddChar.map_zero_eq_one,
    mul_one, show (1 : ZMod 2) ≠ 0 by decide, ite_false]
  intro h
  have hroot : (Real.sqrt ((2 : ℝ) / 3) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2 / 3)
  have h2 : ((2 : ℂ)⁻¹) ≠ 0 := by norm_num
  have h' := mul_right_cancel₀ h2 h
  have he := ZMod.injective_stdAddChar (mul_left_cancel₀ hroot h')
  exact (by decide : (1 : ZMod 3) ≠ 2) he

end Qatlib.Papers.AffineHSP02.MainResults
