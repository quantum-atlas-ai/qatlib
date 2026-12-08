/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AffineHSP02.MainResults.ProjectorRank

@[expose] public section

/-!
# Born weights of an informative Fourier block

The rank-one block in [MooreEtAl2002], §3, contributes an informative
representation label with mass `q / p`. Its columns are equiprobable.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.AffineHSP02.MainResults

namespace Qatlib.Papers.AffineHSP02.MainResults

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Summing a Fourier block over a shifted coset only permutes its rows
and multiplies each row by a phase. -/
noncomputable def informativeBlock (k b : ℕ) (x : ZMod q → ZMod p)
    (row : ZMod q ≃ ZMod q) (shift : ZMod q → ZMod p) (s t : ZMod q) : ℂ :=
  (Real.sqrt ((q : ℝ) / p) : ℂ) *
    (ZMod.stdAddChar (shift s) * proj k b x (row s) t)

/-- Every representation row and column pair has the same conditional
square magnitude before normalization of the whole representation block. -/
theorem informative_entry_mass (k b : ℕ) (x : ZMod q → ZMod p)
    (row : ZMod q ≃ ZMod q) (shift : ZMod q → ZMod p) (s t : ZMod q) :
    ‖informativeBlock k b x row shift s t‖ ^ 2 = 1 / ((p : ℝ) * q) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  simp only [informativeBlock, proj, Matrix.smul_apply, smul_eq_mul, projNum,
    Complex.norm_mul, norm_stdAddChar_coe, mul_one, norm_inv, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  rw [Real.sq_sqrt (by positivity : 0 ≤ (q : ℝ) / p)]
  field_simp

/-- One particular column in an informative block has probability
`1 / p` before conditioning. -/
theorem informative_column_mass (k b : ℕ) (x : ZMod q → ZMod p)
    (row : ZMod q ≃ ZMod q) (shift : ZMod q → ZMod p) (t : ZMod q) :
    (∑ s : ZMod q, ‖informativeBlock k b x row shift s t‖ ^ 2) = 1 / (p : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  simp only [informative_entry_mass, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

/-- The Born mass of each informative representation is `q / p`, as
stated before the source's column measurement. -/
theorem informative_rep_mass (k b : ℕ) (x : ZMod q → ZMod p)
    (row : ZMod q ≃ ZMod q) (shift : ZMod q → ZMod p) :
    (∑ t : ZMod q, ∑ s : ZMod q, ‖informativeBlock k b x row shift s t‖ ^ 2) = (q : ℝ) / p := by
  simp only [informative_column_mass, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

end Qatlib.Papers.AffineHSP02.MainResults
