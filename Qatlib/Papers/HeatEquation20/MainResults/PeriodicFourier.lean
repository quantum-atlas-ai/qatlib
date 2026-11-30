/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Ring

/-!
# Fourier modes of the periodic heat stencil

The periodic stencil in Appendix A is a sum of a forward and a backward
shift minus twice the identity. Its multiplier is the sine-squared
eigenvalue in equation (A4). On a product grid the stencil sums the same
updates along each individual coordinate.

## References

* [LindenMontanaroShao2020]
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.HeatEquation20

variable {N : ℕ} [NeZero N]

/-- The source periodic stencil, written as an operator on grid functions. -/
noncomputable def periodicLaplacian (f : ZMod N → ℂ) : ZMod N → ℂ :=
  (fun x => f (x + 1)) + (fun x => f (x + -1)) - (2 : ℂ) • f

/-- The real Fourier multiplier of one coordinate of the periodic grid. -/
noncomputable def periodicEigenvalue (k : ZMod N) : ℝ :=
  -4 * Real.sin (Real.pi * k.val / N) ^ 2

private theorem char_eq_exp (k : ZMod N) :
    ZMod.stdAddChar k = Complex.exp (((2 * Real.pi * k.val / N : ℝ) : ℂ) * Complex.I) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  push_cast
  congr 1
  ring

private theorem char_neg_eq_exp (k : ZMod N) :
    ZMod.stdAddChar (-k) = Complex.exp (-((2 * Real.pi * k.val / N : ℝ) : ℂ) * Complex.I) := by
  have h := ZMod.stdAddChar_coe (N := N) (-(k.val : ℤ))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  push_cast
  congr 1
  ring

private theorem char_pair (k : ZMod N) :
    ZMod.stdAddChar k + ZMod.stdAddChar (-k) - 2 = (periodicEigenvalue k : ℂ) := by
  rw [char_eq_exp, char_neg_eq_exp, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have ht : 2 * Real.pi * (k.val : ℝ) / N = 2 * (Real.pi * k.val / N) := by ring
  rw [ht, Real.cos_two_mul_eq_one_sub, periodicEigenvalue]
  push_cast
  ring

private theorem dft_shift (f : ZMod N → ℂ) (a k : ZMod N) :
    ZMod.dft (fun x => f (x + a)) k = ZMod.stdAddChar (a * k) * ZMod.dft f k := by
  rw [ZMod.dft_apply, ZMod.dft_apply, Finset.mul_sum]
  simp only [smul_eq_mul]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro j
  change ZMod.stdAddChar (-(j * k)) * f (j + a) =
    ZMod.stdAddChar (a * k) * (ZMod.stdAddChar (-((j + a) * k)) * f (j + a))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- The invertible cyclic discrete Fourier transform diagonalizes the
periodic stencil. Its scalar normalization does not affect the multiplier. -/
theorem dft_periodicLaplacian (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (periodicLaplacian f) k = (periodicEigenvalue k : ℂ) * ZMod.dft f k := by
  rw [periodicLaplacian, map_sub, map_add, map_smul]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dft_shift,
    one_mul, neg_mul, ← char_pair]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sum of one-coordinate periodic stencils on the product grid. -/
noncomputable def periodicGridLaplacian (f : (ι → ZMod N) → ℂ) (x : ι → ZMod N) : ℂ :=
  ∑ j, (f (Function.update x j (x j + 1)) + f (Function.update x j (x j + -1)) - 2 * f x)

/-- The product Fourier mode with one frequency label per grid coordinate. -/
noncomputable def gridCharacter (k x : ι → ZMod N) : ℂ :=
  ∏ j, ZMod.stdAddChar (x j * k j)

omit [DecidableEq ι] in
/-- The product Fourier mode is nonzero, as its value at the origin is one. -/
theorem gridCharacter_zero (k : ι → ZMod N) : gridCharacter k 0 = 1 := by
  simp [gridCharacter]

private theorem gridCharacter_update (k x : ι → ZMod N) (j : ι) (a : ZMod N) :
    gridCharacter k (Function.update x j (x j + a)) =
      ZMod.stdAddChar (a * k j) * gridCharacter k x := by
  unfold gridCharacter
  rw [← Finset.mul_prod_erase Finset.univ
      (fun i => ZMod.stdAddChar (Function.update x j (x j + a) i * k i)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => ZMod.stdAddChar (x i * k i)) (Finset.mem_univ j)]
  rw [Function.update_self, add_mul, AddChar.map_add_eq_mul]
  have hprod :
      (∏ i ∈ Finset.univ.erase j, ZMod.stdAddChar (Function.update x j (x j + a) i * k i)) =
        ∏ i ∈ Finset.univ.erase j, ZMod.stdAddChar (x i * k i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod]
  ring

/-- On the product grid, every Fourier character is a nonzero eigenmode
with eigenvalue the sum of the individual sine-squared multipliers. -/
theorem periodicGridLaplacian_character (k x : ι → ZMod N) :
    periodicGridLaplacian (gridCharacter k) x =
      (∑ j, (periodicEigenvalue (k j) : ℂ)) * gridCharacter k x := by
  rw [periodicGridLaplacian, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [gridCharacter_update k x j 1, gridCharacter_update k x j (-1)]
  simp only [one_mul, neg_mul, ← char_pair]
  ring

end Qatlib.Papers.HeatEquation20
