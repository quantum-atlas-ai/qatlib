/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Qatlib.Papers.PauliPrecond26.DirectEncoding.SourceDirectEncoding

@[expose] public section

/-!
# The sine signal of direct Pauli encoding

The single-control circuit's algebraic sine part is identified with Hermitian matrix
functional calculus, as used in Proposition 15, Appendix B, Eq. (B6).
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix NormedSpace
open Qatlib.Papers.PauliPrecond26.DirectEncoding
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.PauliPrecond26.DirectEncoding

/-- The imaginary-sine part of the Hamiltonian evolution is the real sine functional calculus
of its Hermitian generator. -/
theorem sine_part_exp_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    sinPart (exp (Complex.I • H)) = hH.cfc Real.sin := by
  let C := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
  let h : ι → ℂ := fun i => (hH.eigenvalues i : ℂ)
  let D := Matrix.diagonal (fun i => Complex.I * h i)
  have hspec : H = C (Matrix.diagonal h) := hH.spectral_theorem
  have hscaled : Complex.I • H = C D := by
    rw [hspec, ← map_smul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [D, hij, smul_eq_mul]
  have hexp : exp (Complex.I • H) = C (exp D) := by
    rw [hscaled]
    exact Matrix.exp_units_conj (Unitary.toUnits hH.eigenvectorUnitary) D
  rw [hexp, sinPart, ← Matrix.star_eq_conjTranspose, ← map_star, ← map_sub, ← map_smul]
  change C _ = C (Matrix.diagonal fun i => (Real.sin (hH.eigenvalues i) : ℂ))
  congr 1
  dsimp only [D]
  rw [Matrix.exp_diagonal]
  simp only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    change (2 * Complex.I)⁻¹ *
        (Complex.exp (Complex.I * h i) - (starRingEnd ℂ) (Complex.exp (Complex.I * h i))) =
      ((Real.sin (hH.eigenvalues i)) : ℂ)
    rw [← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (Complex.I * h i) = -(h i * Complex.I) := by
      simp [h, mul_comm]
    rw [hconj, Complex.ofReal_sin, Complex.sin, mul_comm Complex.I (h i)]
    change (2 * Complex.I)⁻¹ *
        (Complex.exp (h i * Complex.I) - Complex.exp (-(h i * Complex.I))) =
      (Complex.exp (-(h i) * Complex.I) - Complex.exp (h i * Complex.I)) * Complex.I / 2
    rw [neg_mul]
    field_simp [Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
    ring
  · simp [hij]

/-- Applying the real inverse sine to the signal of the controlled-exponential gadget
recovers a Hermitian generator in the principal branch of the sine. -/
theorem arcsin_of_sine_part_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hbound : ‖H‖ ≤ Real.pi / 2) :
    cfc Real.arcsin (sinPart (exp (Complex.I • H))) = H := by
  rw [sine_part_exp_eq_cfc hH, ← hH.cfc_eq Real.sin,
      ← cfc_comp Real.arcsin Real.sin H hH.isSelfAdjoint
        Real.continuous_arcsin.continuousOn Real.continuous_sin.continuousOn]
  calc
    cfc (Real.arcsin ∘ Real.sin) H = cfc (id : ℝ → ℝ) H := by
      apply cfc_congr
      intro x hx
      have ⟨i, _⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
      let _ : Nonempty ι := ⟨i⟩
      have hxnorm := (spectrum.norm_le_norm_of_mem hx).trans hbound
      rw [Real.norm_eq_abs] at hxnorm
      exact Real.arcsin_sin (abs_le.mp hxnorm).1 (abs_le.mp hxnorm).2
    _ = H := cfc_id ℝ H hH.isSelfAdjoint

end Qatlib.Papers.PauliPrecond26.DirectEncoding
