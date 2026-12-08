/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum.Basic

@[expose] public section

/-!
# The printed multiparameter measurement

[XieXuChenWang2018], Eq. (21) of the [fixed preprint](https://arxiv.org/pdf/1708.01357v2),
uses one reference basis direction for every pair of signed effects.
For two parameters and one use of each encoder, their sum gives a negative
diagonal entry in the reject effect. This concerns the printed multiparameter
measurement at the stated parameter choice.
-/

namespace Qatlib.Papers.CryptMet17.MainResults

open scoped ComplexOrder
set_option autoImplicit false
set_option warningAsError true

/-- The coordinate basis vector for the given label. -/
noncomputable def basisVector (k : Fin 4) : Fin 4 → ℂ :=
  fun i => if i = k then 1 else 0

/-- Eq. (21)'s signed effect at one use of the encoder, supported on labels
zero and `j`. -/
noncomputable def signedEffect (j : Fin 4) (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a b => (1 / 2 : ℂ) *
    (basisVector 0 a + s * basisVector j a) * star (basisVector 0 b + s * basisVector j b)

/-- The printed reject effect at two parameters, one encoder use per parameter
and dimension four. -/
noncomputable def printedRemainder : Matrix (Fin 4) (Fin 4) ℂ :=
  1 - (signedEffect 1 1 + signedEffect 1 (-1) + signedEffect 2 1 + signedEffect 2 (-1))

/-- The printed reject effect has reference diagonal entry minus one, so it
cannot be positive semidefinite. -/
theorem printed_remainder_not_psd :
    printedRemainder 0 0 = (-1 : ℂ) ∧ ¬ printedRemainder.PosSemidef := by
  have hd : printedRemainder 0 0 = (-1 : ℂ) := by
    norm_num [printedRemainder, signedEffect, basisVector, Matrix.one_apply]
  refine ⟨hd, fun h => ?_⟩
  have hn : 0 ≤ printedRemainder 0 0 := h.diag_nonneg
  rw [hd, Complex.nonneg_iff] at hn
  norm_num at hn

end Qatlib.Papers.CryptMet17.MainResults
