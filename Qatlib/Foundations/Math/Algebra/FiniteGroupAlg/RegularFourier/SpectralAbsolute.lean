/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Algebra.FiniteGroupAlg.RegularFourier.CharacterTransform
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Order

/-!
# Spectral absolute value in the real convolution algebra

The coefficient function is obtained by inverse Fourier transform of the
absolute eigenvalues. Conjugate frequencies give real, even coefficients.
For a real symmetric input matrix, the resulting matrix is positive
semidefinite and squares to the square of the input. The trace is the sum of
absolute eigenvalues, hence the trace norm of the symmetric input.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.FiniteGroupAlg.RegularFourier

open Matrix
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
/-- The convolution matrix is symmetric exactly when the coefficients are even. -/
theorem convolutionMatrix_isSymm_iff (f : G → ℝ) :
    (convolutionMatrix f).IsSymm ↔ ∀ x, f (-x) = f x := by
  constructor
  · intro h x
    simpa [convolutionMatrix] using h.apply x 0
  · intro h
    apply Matrix.IsSymm.ext
    intro x y
    change f (y - x) = f (x - y)
    rw [← neg_sub, h]

/-- Conjugation of a real coefficient spectrum is frequency negation. -/
theorem star_spectrum_real (f : G → ℝ) (χ : AddChar G ℂ) :
    star (spectrum (fun x => (f x : ℂ)) χ) = spectrum (fun x => (f x : ℂ)) (-χ) := by
  simp only [spectrum, star_sum, star_mul', AddChar.neg_apply, char_neg_eq_star,
    Complex.star_def, Complex.conj_ofReal]

/-- For even real coefficients, all Fourier eigenvalues are real. -/
theorem star_spectrum_eq_self_of_even (f : G → ℝ) (hf : ∀ x, f (-x) = f x) (χ : AddChar G ℂ) :
    star (spectrum (fun x => (f x : ℂ)) χ) = spectrum (fun x => (f x : ℂ)) χ := by
  rw [star_spectrum_real]
  unfold spectrum
  simpa only [Equiv.neg_apply, hf, AddChar.neg_apply] using
    Equiv.sum_comp (Equiv.neg G) (fun x : G => (f x : ℂ) * χ x)

/-- Inverting an even, real function on the dual group gives real coefficients. -/
theorem star_inverseSpectrum_real_even (h : AddChar G ℂ → ℝ) (hh : ∀ χ, h (-χ) = h χ) (x : G) :
    star (inverseSpectrum (fun χ => (h χ : ℂ)) x) =
      inverseSpectrum (fun χ => (h χ : ℂ)) x := by
  have hs (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  unfold inverseSpectrum
  simp only [star_mul', star_inv₀, star_natCast, star_sum, hs]
  congr 1
  calc
    _ = ∑ χ : AddChar G ℂ, (h (-χ) : ℂ) * (-χ) (-x) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [hh, AddChar.neg_apply, ← char_neg_eq_star]
    _ = _ := Equiv.sum_comp (Equiv.neg (AddChar G ℂ)) (fun χ => (h χ : ℂ) * χ (-x))

/-- The real coefficient function whose Fourier spectrum is the modulus of the input spectrum. -/
noncomputable def absoluteCoefficients (f : G → ℝ) (x : G) : ℝ :=
  (inverseSpectrum (fun χ => (‖spectrum (fun y => (f y : ℂ)) χ‖ : ℂ)) x).re

/-- The absolute eigenvalues of a real convolution matrix are invariant under frequency negation. -/
theorem norm_spectrum_neg (f : G → ℝ) (χ : AddChar G ℂ) :
    ‖spectrum (fun x => (f x : ℂ)) (-χ)‖ = ‖spectrum (fun x => (f x : ℂ)) χ‖ := by
  rw [← star_spectrum_real, norm_star]

/-- The real absolute coefficients have the prescribed nonnegative Fourier spectrum. -/
theorem spectrum_absoluteCoefficients (f : G → ℝ) (χ : AddChar G ℂ) :
    spectrum (fun x => (absoluteCoefficients f x : ℂ)) χ =
      (‖spectrum (fun x => (f x : ℂ)) χ‖ : ℂ) := by
  let h : AddChar G ℂ → ℝ := fun ψ => ‖spectrum (fun x => (f x : ℂ)) ψ‖
  have he : (fun x : G => (absoluteCoefficients f x : ℂ)) =
      inverseSpectrum (fun ψ => (h ψ : ℂ)) := by
    funext x
    exact Complex.conj_eq_iff_re.mp (star_inverseSpectrum_real_even h (norm_spectrum_neg f) x)
  rw [he, spectrum_inverseSpectrum]

variable [DecidableEq G]

/-- The Fourier change of basis with all characters as row indices. -/
private noncomputable def fullFourier (G : Type*) [AddCommGroup G] [Fintype G] :
    Matrix (AddChar G ℂ) G ℂ :=
  fourierMatrix (Equiv.refl _)

/-- Undoing the Fourier change of basis recovers a convolution matrix from its spectrum. -/
private theorem convolutionMatrix_eq_spectral (f : G → ℂ) :
    convolutionMatrix f = (fullFourier G)ᴴ * diagonal (spectrum f) * fullFourier G := by
  classical
  have hD : fullFourier G * convolutionMatrix f * (fullFourier G)ᴴ = diagonal (spectrum f) :=
    fourierMatrix_diagonalizes (Equiv.refl _) f
  have hF : (fullFourier G)ᴴ * fullFourier G = 1 :=
    fourierMatrix_adjoint_mul (Equiv.refl _)
  rw [← hD]
  simp only [← Matrix.mul_assoc, hF, Matrix.one_mul]
  rw [Matrix.mul_assoc (convolutionMatrix f), hF, Matrix.mul_one]

/-- The Euclidean operator norm of convolution is the maximum modulus of its Fourier spectrum. -/
theorem norm_convolutionMatrix (f : G → ℂ) :
    ‖convolutionMatrix f‖ = ‖spectrum f‖ := by
  classical
  let F := fullFourier G
  let A := convolutionMatrix f
  let D := diagonal (spectrum f)
  have hF : ‖F‖ = 1 := by
    have hs := Matrix.l2_opNorm_conjTranspose_mul_self F
    rw [show Fᴴ * F = 1 from fourierMatrix_adjoint_mul (Equiv.refl _), norm_one] at hs
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa [pow_two] using hs.symm)
  have hF' := Matrix.l2_opNorm_conjTranspose F
  rw [hF] at hF'
  have hA : A = Fᴴ * D * F := convolutionMatrix_eq_spectral f
  have hD : F * A * Fᴴ = D := fourierMatrix_diagonalizes (Equiv.refl _) f
  rw [← Matrix.l2_opNorm_diagonal (spectrum f)]
  change ‖A‖ = ‖D‖
  apply le_antisymm
  · calc
      ‖A‖ = ‖Fᴴ * D * F‖ := congrArg norm hA
      _ ≤ (‖Fᴴ‖ * ‖D‖) * ‖F‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ = ‖D‖ := by simp [hF, hF']
  · calc
      ‖D‖ = ‖F * A * Fᴴ‖ := congrArg norm hD.symm
      _ ≤ (‖F‖ * ‖A‖) * ‖Fᴴ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ = ‖A‖ := by simp [hF, hF']

/-- The inverse transform of the absolute spectrum gives a positive semidefinite real matrix. -/
theorem absoluteCoefficients_posSemidef (f : G → ℝ) :
    (convolutionMatrix (absoluteCoefficients f)).PosSemidef := by
  classical
  let B := convolutionMatrix (absoluteCoefficients f)
  have hc : (B.map Complex.ofReal).PosSemidef := by
    change (convolutionMatrix (fun x => (absoluteCoefficients f x : ℂ))).PosSemidef
    rw [convolutionMatrix_eq_spectral, funext (spectrum_absoluteCoefficients f)]
    refine (Matrix.PosSemidef.diagonal fun χ => ?_).conjTranspose_mul_mul_same _
    exact Complex.zero_le_real.2 (norm_nonneg _)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (Matrix.isHermitian_map_iff (f := Complex.ofReal)
      (fun r => by simp) Complex.ofReal_injective).mp hc.isHermitian
  · intro v
    have hv := hc.dotProduct_mulVec_nonneg (Complex.ofReal ∘ v)
    have hstar : star (Complex.ofReal ∘ v) = Complex.ofRealHom ∘ star v := by
      funext x
      simp
    have hmul : Complex.ofRealHom ∘ (B *ᵥ v) = B.map Complex.ofReal *ᵥ (Complex.ofReal ∘ v) :=
      funext (Complex.ofRealHom.map_mulVec B v)
    rw [hstar, ← hmul, ← Complex.ofRealHom.map_dotProduct] at hv
    exact Complex.zero_le_real.mp hv

/-- For even real coefficients the absolute matrix is a positive semidefinite square root
of the square of the original symmetric matrix, inside the same real convolution algebra. -/
theorem absoluteCoefficients_sq (f : G → ℝ) (hf : (convolutionMatrix f).IsSymm) :
    convolutionMatrix (absoluteCoefficients f) * convolutionMatrix (absoluteCoefficients f) =
      convolutionMatrix f * convolutionMatrix f := by
  classical
  let F := fullFourier G
  have hFF : F * Fᴴ = 1 := fourierMatrix_mul_adjoint (Equiv.refl _)
  have hmul (g : G → ℂ) :
      convolutionMatrix g * convolutionMatrix g =
        Fᴴ * diagonal (fun χ => spectrum g χ * spectrum g χ) * F := by
    rw [convolutionMatrix_eq_spectral g]
    change (Fᴴ * diagonal (spectrum g) * F) * (Fᴴ * diagonal (spectrum g) * F) = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F Fᴴ, hFF, Matrix.one_mul, ← Matrix.mul_assoc (diagonal (spectrum g)),
      diagonal_mul_diagonal]
  have hSquare (χ : AddChar G ℂ) :
      (‖spectrum (fun x => (f x : ℂ)) χ‖ : ℂ) *
        (‖spectrum (fun x => (f x : ℂ)) χ‖ : ℂ) =
        spectrum (fun x => (f x : ℂ)) χ * spectrum (fun x => (f x : ℂ)) χ := by
    rw [← pow_two, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self, ← Complex.star_def,
      star_spectrum_eq_self_of_even f ((convolutionMatrix_isSymm_iff f).mp hf)]
  apply (Matrix.map_injective (f := Complex.ofReal) Complex.ofReal_injective)
  let A := convolutionMatrix f
  let B := convolutionMatrix (absoluteCoefficients f)
  change (B * B).map Complex.ofRealHom = (A * A).map Complex.ofRealHom
  simp only [Matrix.map_mul]
  change convolutionMatrix (fun x => (absoluteCoefficients f x : ℂ)) *
      convolutionMatrix (fun x => (absoluteCoefficients f x : ℂ)) =
    convolutionMatrix (fun x => (f x : ℂ)) * convolutionMatrix (fun x => (f x : ℂ))
  simp only [hmul, spectrum_absoluteCoefficients, hSquare]

/-- The trace of the spectral absolute matrix sums the magnitudes of the Fourier eigenvalues. -/
theorem trace_absoluteCoefficients (f : G → ℝ) :
    (convolutionMatrix (absoluteCoefficients f)).trace =
      ∑ χ, ‖spectrum (fun x => (f x : ℂ)) χ‖ := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, show (↑(convolutionMatrix (absoluteCoefficients f)).trace : ℂ) =
      ((convolutionMatrix (absoluteCoefficients f)).map Complex.ofReal).trace from
    AddMonoidHom.map_trace Complex.ofRealHom _]
  change (convolutionMatrix (fun x => (absoluteCoefficients f x : ℂ))).trace = _
  rw [convolutionMatrix_eq_spectral, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show fullFourier G * (fullFourier G)ᴴ = 1 from fourierMatrix_mul_adjoint (Equiv.refl _),
    one_mul, trace_diagonal]
  simp only [spectrum_absoluteCoefficients]

end Qatlib.Foundations.FiniteGroupAlg.RegularFourier
