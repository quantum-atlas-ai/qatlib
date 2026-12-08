/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PandyaAME26.Exact
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.Basic

/-!
oq_implements: ame-four-six-levels

# Pandya's real AME(4,6) state

The state is indexed by the four computational basis labels (a,b,c,d).
The six orientations of a 2+2 bipartition use the party order in `assemble`.

[PandyaAME26], Section II, Equation (1) and Table 1.
[Paper, revision 2](https://arxiv.org/abs/2610.16673v2).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Qatlib.Papers.PandyaAME26

noncomputable section

/-- Evaluate the exact numerator at the positive real square root of 2. -/
def realEval : Zsqrtd 2 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 2, by exact_mod_cast Real.mul_self_sqrt (x := 2) (by norm_num)⟩

/-- The real evaluation sends the two integer components to `re + im * √2`. -/
theorem realEval_apply (z : Zsqrtd 2) :
    realEval z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 := rfl

/-- Include the real evaluated numerators in the Hilbert-space scalar field. -/
def complexEval : Zsqrtd 2 →+* ℂ :=
  Complex.ofRealHom.comp realEval

/-- Computational-basis amplitudes of the four-party pure state. -/
def amplitude (x : BasisIndex) : ℂ :=
  ((realEval (numerator x) / Real.sqrt 72 : ℝ) : ℂ)

/-- Complex conjugation fixes each amplitude of the real witness. -/
@[simp] theorem star_amplitude (x : BasisIndex) : star (amplitude x) = amplitude x :=
  Complex.conj_ofReal _

/-- Matrix of the outer product `|ψ⟩⟨ψ|` in the computational basis. -/
def density : Matrix BasisIndex BasisIndex ℂ :=
  fun x y => amplitude x * star (amplitude y)

/-- Trace both discarded parties by summing along equal discarded coordinates. -/
def partialTrace (p : Retained) : Matrix Pair Pair ℂ :=
  fun x y => ∑ z : Pair, density (assemble p x z) (assemble p y z)

/-- A density-matrix entry is the evaluated product of the numerators divided by 72. -/
private theorem amplitude_product (x y : BasisIndex) :
    amplitude x * star (amplitude y) =
      complexEval (numerator x * numerator y) / 72 := by
  have hs : ((Real.sqrt 72 : ℝ) : ℂ) * ((Real.sqrt 72 : ℝ) : ℂ) = 72 := by
    exact_mod_cast Real.mul_self_sqrt (x := 72) (by norm_num)
  rw [star_amplitude]
  simp only [amplitude, Complex.ofReal_div]
  rw [div_mul_div_comm, hs, map_mul]
  rfl

/-- A reduced density matrix has diagonal entries `1/36` and zero off the diagonal. -/
theorem partialTrace_apply (p : Retained) (x y : Pair) :
    partialTrace p x y = if x = y then (1 : ℂ) / 36 else 0 := by
  calc
    partialTrace p x y = complexEval (exactGram p x y) / 72 := by
      simp only [partialTrace, density, amplitude_product, div_eq_mul_inv,
        ← Finset.sum_mul, ← map_sum, exactGram]
    _ = _ := by
      rw [exactGram_eq]
      by_cases h : x = y <;> norm_num [exactDelta, h, map_ofNat]

/-- Each of the six two-body reduced density matrices is maximally mixed. -/
theorem partialTrace_eq (p : Retained) :
    partialTrace p = ((1 : ℂ) / 36) • (1 : Matrix Pair Pair ℂ) := by
  ext x y
  by_cases h : x = y <;> simp [partialTrace_apply, h]

/-- The same identities in the original integer normalization. -/
theorem scaled_partialTrace (p : Retained) :
    (72 : ℂ) • partialTrace p = (2 : ℂ) • (1 : Matrix Pair Pair ℂ) := by
  rw [partialTrace_eq, smul_smul]
  norm_num

/-- Normalization in the four-party computational basis. -/
theorem normalized : ∑ x : BasisIndex, Complex.normSq (amplitude x) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp only [← Complex.mul_conj, ← Complex.star_def]
  rw [Fintype.sum_prod_type]
  change (∑ x : Pair, partialTrace .ab x x) = 1
  simp only [partialTrace_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- The matrix of `6ψ`, rows indexed by the retained pair and columns by its complement. -/
def flatten (p : Retained) : Matrix Pair Pair ℂ :=
  fun x z => 6 * amplitude (assemble p x z)

/-- The row Gram matrix of the flattening is 36 times the associated reduced state. -/
theorem flatten_gram (p : Retained) :
    flatten p * (flatten p)ᴴ = (36 : ℂ) • partialTrace p := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    flatten, partialTrace, density, Finset.mul_sum, star_mul, star_amplitude]
  apply Finset.sum_congr rfl
  intro z _
  rw [show star (6 : ℂ) = 6 by norm_num [Complex.star_def]]
  ring

/-- The rows of every flattening are orthonormal. -/
theorem flatten_mul_adjoint (p : Retained) : flatten p * (flatten p)ᴴ = 1 := by
  rw [flatten_gram, partialTrace_eq, smul_smul]
  norm_num

/-- Reversing a cut gives the adjoint because all amplitudes are real. -/
theorem flatten_complement (p : Retained) : flatten p.complement = (flatten p)ᴴ := by
  ext x y
  simp only [flatten, assemble_complement, Matrix.conjTranspose_apply, star_mul, star_amplitude]
  rw [show star (6 : ℂ) = 6 by norm_num [Complex.star_def], mul_comm]

/-- The columns of every flattening are orthonormal. -/
theorem flatten_adjoint_mul (p : Retained) : (flatten p)ᴴ * flatten p = 1 := by
  simpa only [flatten_complement, Matrix.conjTranspose_conjTranspose] using
    flatten_mul_adjoint p.complement

/-- In particular, the three cuts AB|CD, AC|BD and AD|BC give unitary matrices. -/
theorem flatten_unitary (p : Retained) : flatten p ∈ unitary (Matrix Pair Pair ℂ) :=
  Unitary.mem_iff.mpr ⟨flatten_adjoint_mul p, flatten_mul_adjoint p⟩

end

end Qatlib.Papers.PandyaAME26
