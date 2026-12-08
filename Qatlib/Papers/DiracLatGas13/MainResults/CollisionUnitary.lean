/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiracLatGas13.MainResults.ChiralCollide
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Unitarity of the local lattice-gas collision

[Yepez, Appendix C](https://arxiv.org/pdf/1307.3595v1)
gives a four-state occupation matrix with a hopping phase and
trigonometric coefficients. Its adjoint reverses the imaginary
coefficient and the resulting matrix product is the identity.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Papers.DiracLatGas13.MainResults (upsilon4 upsilon4_mul)

namespace Qatlib.Papers.DiracLatGas13.MainResults

/-- The Appendix C collision adjoint reverses the imaginary hyperbolic coefficient
while retaining the two conjugate transition phases. -/
theorem gas_collide_adjoint (b s B : ℂ) (hb : star b = b) (hs : star s = -s) :
    (upsilon4 b s B)ᴴ = upsilon4 b (-s) B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upsilon4, Matrix.conjTranspose_apply, hb, hs] <;> ring

/-- The four-state occupation collision of Appendix C is unitary for the physical
trigonometric coefficients and unit-modulus hopping phase. -/
theorem gas_collide_unitary (b r : ℝ) (B : ℂ) (hbr : b ^ 2 + r ^ 2 = 1)
    (hB : B * star B = 1) :
    upsilon4 (b : ℂ) ((r : ℂ) * Complex.I) B ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  let s : ℂ := (r : ℂ) * Complex.I
  have hb : star (b : ℂ) = (b : ℂ) := by simp
  have hs : star s = -s := by simp [s, mul_neg]
  have hh : (b : ℂ) * b + s * -s = 1 := by
    have hbr' : (b : ℂ) ^ 2 + (r : ℂ) ^ 2 = 1 := by exact_mod_cast hbr
    calc
      _ = (b : ℂ) ^ 2 - (r : ℂ) ^ 2 * Complex.I ^ 2 := by dsimp [s]; ring
      _ = 1 := by rw [Complex.I_sq]; simpa using hbr'
  have hz : upsilon4 1 0 B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upsilon4]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    gas_collide_adjoint _ _ _ hb hs, upsilon4_mul _ _ _ _ _ hB]
  have hh' : (b : ℂ) * b + -s * s = 1 := by
    calc
      _ = (b : ℂ) * b + s * -s := by ring
      _ = 1 := hh
  rw [hh', show (b : ℂ) * s + -s * b = 0 by ring, hz]

end Qatlib.Papers.DiracLatGas13.MainResults
