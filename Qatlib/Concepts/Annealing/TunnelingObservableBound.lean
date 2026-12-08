/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transverse fields and observable speed

In matrix coordinates, the commutator with a diagonal potential weighs a
transverse matrix entry by the energy difference of its two indices. On a
complex Hilbert space the centered energy norm gives the variance, including
the covariance term for a sum of a driver and a potential.

For a real-time Schrödinger trajectory in units with ℏ = 1, the expectation
derivative is the real part of the commutator expectation multiplied by
the imaginary unit. Centering the two observables and applying Cauchy–Schwarz
gives the Mandelstam–Tamm type bound.
-/

@[expose] public section

namespace Qatlib.Concepts.Annealing.TunnelingObservableBound

open scoped InnerProductSpace

section MatrixModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A potential that is diagonal in the chosen configuration basis. -/
def diagonalPotential (energy : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => Complex.ofReal (energy i)

/-- A transverse coupling along a basis flip. -/
def transverseStep (flip : ι ≃ ι) (coupling : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if flip i = j then Complex.ofReal coupling else 0

omit [Fintype ι] in
/-- A real coupling along an involutive flip is Hermitian. -/
theorem transverseStep_hermitian (flip : ι ≃ ι) (coupling : ℝ) (involution : Function.Involutive flip) :
    (transverseStep flip coupling).IsHermitian := by
  change (transverseStep flip coupling).conjTranspose = transverseStep flip coupling
  ext i j
  have reverse : flip j = i ↔ flip i = j := by
    constructor
    · intro h
      have applied := congrArg (fun x => flip x) h
      rw [involution j] at applied
      exact applied.symm
    · intro h
      have applied := congrArg (fun x => flip x) h
      rw [involution i] at applied
      exact applied.symm
  by_cases eq : flip i = j
  · simp [Matrix.conjTranspose_apply, transverseStep, eq, reverse.mpr eq]
  · have reverseNe : flip j ≠ i := fun h => eq (reverse.mp h)
    simp [Matrix.conjTranspose_apply, transverseStep, eq, reverseNe]

/-- The matrix commutator with the order fixed by Schrödinger evolution. -/
def matrixCommutator (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ := A * B - B * A

/-- The potential commutator multiplies each transition entry by its energy difference. -/
theorem diagonal_commutator_entry (A : Matrix ι ι ℂ) (energy : ι → ℝ) (i j : ι) :
    matrixCommutator A (diagonalPotential energy) i j =
      A i j * Complex.ofReal (energy j - energy i) := by
  rw [matrixCommutator, Matrix.sub_apply, diagonalPotential, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Complex.ofReal_sub]
  ring

/-- A transverse flip couples only its addressed configurations in the potential commutator. -/
theorem transverse_commutator_entry (flip : ι ≃ ι) (coupling : ℝ) (energy : ι → ℝ) (i j : ι) :
    matrixCommutator (transverseStep flip coupling) (diagonalPotential energy) i j =
      if flip i = j then Complex.ofReal (coupling * (energy j - energy i)) else 0 := by
  rw [diagonal_commutator_entry]
  by_cases h : flip i = j <;> simp [transverseStep, h, Complex.ofReal_mul]

end MatrixModel

section HilbertModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem symmetric_inner {A : E →L[ℂ] E} (hA : A.toLinearMap.IsSymmetric) (x y : E) :
    inner ℂ (A x) y = inner ℂ x (A y) := hA x y

/-- The real part of the expectation pairing of an observable with the state. -/
def expectation (A : E →L[ℂ] E) (ψ : E) : ℝ := (inner ℂ ψ (A ψ)).re

/-- Apply the observable after subtracting its expectation from the diagonal. -/
def fluctuation (A : E →L[ℂ] E) (ψ : E) : E :=
  A ψ - Complex.ofReal (expectation A ψ) • ψ

/-- Energy variance as the squared norm of the centered observable applied to the state. -/
def variance (A : E →L[ℂ] E) (ψ : E) : ℝ := ‖fluctuation A ψ‖ ^ 2

/-- For a symmetric observable the centered norm equals the second moment minus the mean square. -/
theorem variance_eq_second_moment (A : E →L[ℂ] E) (symmetric : A.toLinearMap.IsSymmetric)
    (ψ : E) (normalized : ‖ψ‖ = 1) :
    variance A ψ = (inner ℂ ψ (A (A ψ))).re - expectation A ψ ^ 2 := by
  let mean := expectation A ψ
  have moment : (inner ℂ ψ (A (A ψ))).re = ‖A ψ‖ ^ 2 := by
    rw [← symmetric_inner symmetric ψ (A ψ)]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (A ψ)
  have cross :
      (inner ℂ (A ψ) (Complex.ofReal mean • ψ)).re = mean ^ 2 := by
    rw [inner_smul_right, symmetric_inner symmetric ψ ψ, Complex.mul_re]
    simp [mean, expectation, pow_two]
  have scalarNorm : ‖Complex.ofReal mean • ψ‖ ^ 2 = mean ^ 2 := by
    rw [norm_smul, normalized, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [variance, fluctuation, norm_sub_sq (𝕜 := ℂ), moment]
  change ‖A ψ‖ ^ 2 - 2 * (inner ℂ (A ψ) (Complex.ofReal mean • ψ)).re +
    ‖Complex.ofReal mean • ψ‖ ^ 2 = ‖A ψ‖ ^ 2 - mean ^ 2
  rw [cross, scalarNorm]
  ring

/-- Centering is additive in the Hamiltonian terms at a fixed state. -/
theorem fluctuation_add (T V : E →L[ℂ] E) (ψ : E) :
    fluctuation (T + V) ψ = fluctuation T ψ + fluctuation V ψ := by
  simp [fluctuation, expectation, inner_add_right, add_smul, add_sub_add_comm]

/-- The variance of a driver plus potential includes twice the real centered covariance. -/
theorem variance_add (T V : E →L[ℂ] E) (ψ : E) :
    variance (T + V) ψ = variance T ψ + variance V ψ +
      2 * (inner ℂ (fluctuation T ψ) (fluctuation V ψ)).re := by
  simp only [variance, fluctuation_add, norm_add_sq (𝕜 := ℂ)]
  change ‖fluctuation T ψ‖ ^ 2 + 2 * (inner ℂ (fluctuation T ψ) (fluctuation V ψ)).re +
    ‖fluctuation V ψ‖ ^ 2 = _
  ring

/-- Apply the commutator of two bounded observables to a state. -/
def commutatorAction (H A : E →L[ℂ] E) (ψ : E) : E := H (A ψ) - A (H ψ)

/-- The potential's own contribution cancels in the commutator with the full Hamiltonian. -/
theorem commutatorAction_add_self (T V : E →L[ℂ] E) (ψ : E) :
    commutatorAction (T + V) V ψ = commutatorAction T V ψ := by
  simp [commutatorAction, map_add]

/-- The expectation of a commutator is the difference of the two crossed inner products. -/
theorem commutator_expectation (H A : E →L[ℂ] E)
    (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric) (ψ : E) :
    inner ℂ ψ (commutatorAction H A ψ) = inner ℂ (H ψ) (A ψ) - inner ℂ (A ψ) (H ψ) := by
  rw [commutatorAction, inner_sub_right,
    ← symmetric_inner hH ψ (A ψ), ← symmetric_inner hA ψ (H ψ)]

/-- The Schrödinger equation gives the exact derivative of the complex expectation. -/
theorem hasDerivAt_complex_expectation (H A : E →L[ℂ] E)
    (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric)
    (ψ : ℝ → E) (t : ℝ) (evolution : HasDerivAt ψ ((-Complex.I) • H (ψ t)) t) :
    HasDerivAt (fun s => inner ℂ (ψ s) (A (ψ s)))
      (Complex.I * inner ℂ (ψ t) (commutatorAction H A (ψ t))) t := by
  have applied : HasDerivAt (fun s => A (ψ s)) ((-Complex.I) • A (H (ψ t))) t := by
    simpa [map_smul] using (hasDerivAt_const t (A.restrictScalars ℝ)).clm_apply evolution
  have derivative := evolution.inner ℂ applied
  have conjugate : (starRingEnd ℂ) (-Complex.I) = Complex.I := by simp
  convert derivative using 1
  rw [commutator_expectation H A hH hA, inner_smul_right, inner_smul_left, conjugate,
    ← symmetric_inner hA (ψ t) (H (ψ t))]
  ring

/-- The real expectation changes at the real part of the Schrödinger commutator expression. -/
theorem hasDerivAt_expectation (H A : E →L[ℂ] E)
    (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric)
    (ψ : ℝ → E) (t : ℝ) (evolution : HasDerivAt ψ ((-Complex.I) • H (ψ t)) t) :
    HasDerivAt (fun s => expectation A (ψ s))
      (Complex.I * inner ℂ (ψ t) (commutatorAction H A (ψ t))).re t := by
  simpa [expectation] using (hasDerivAt_const t Complex.reCLM).clm_apply
    (hasDerivAt_complex_expectation H A hH hA ψ t evolution)

/-- Under driver-plus-potential evolution, only the driver's commutator changes potential expectation. -/
theorem hasDerivAt_potential_expectation (T V : E →L[ℂ] E)
    (hT : T.toLinearMap.IsSymmetric) (hV : V.toLinearMap.IsSymmetric)
    (ψ : ℝ → E) (t : ℝ) (evolution : HasDerivAt ψ ((-Complex.I) • (T + V) (ψ t)) t) :
    HasDerivAt (fun s => expectation V (ψ s))
      (Complex.I * inner ℂ (ψ t) (commutatorAction T V (ψ t))).re t := by
  rw [← commutatorAction_add_self T V (ψ t)]
  exact hasDerivAt_expectation (T + V) V (hT.add hV) hV ψ t evolution

/-- A symmetric observable has real diagonal expectations. -/
theorem expectation_im_zero (A : E →L[ℂ] E) (hA : A.toLinearMap.IsSymmetric) (ψ : E) :
    (inner ℂ ψ (A ψ)).im = 0 := by
  have conjugate := (inner_conj_symm (𝕜 := ℂ) (A ψ) ψ).trans (symmetric_inner hA ψ ψ)
  have im : -(inner ℂ ψ (A ψ)).im = (inner ℂ ψ (A ψ)).im :=
    (Complex.conj_im _).symm.trans (congrArg Complex.im conjugate)
  linarith

/-- Subtracting real expectations leaves the imaginary crossed inner product unchanged. -/
theorem fluctuation_cross_im (H A : E →L[ℂ] E)
    (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric) (ψ : E) :
    (inner ℂ (fluctuation H ψ) (fluctuation A ψ)).im = (inner ℂ (H ψ) (A ψ)).im := by
  have hH' : (inner ℂ (H ψ) ψ).im = 0 := by
    rw [symmetric_inner hH ψ ψ, expectation_im_zero H hH]
  have hA' := expectation_im_zero A hA ψ
  have self : (inner ℂ ψ ψ).im = 0 := by rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  simp only [fluctuation, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  simp only [Complex.sub_im, Complex.mul_im, hH', hA', self]
  simp

/-- Cauchy–Schwarz bounds the commutator drift by twice the two centered norms. -/
theorem expectation_drift_le (H A : E →L[ℂ] E)
    (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric) (ψ : E) :
    |(Complex.I * inner ℂ ψ (commutatorAction H A ψ)).re| ≤
      2 * ‖fluctuation H ψ‖ * ‖fluctuation A ψ‖ := by
  have reverse : (inner ℂ (A ψ) (H ψ)).im = -(inner ℂ (H ψ) (A ψ)).im :=
    (congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (A ψ) (H ψ))).symm.trans
      (Complex.conj_im _)
  have derivativeValue :
      (Complex.I * inner ℂ ψ (commutatorAction H A ψ)).re =
        -(2 * (inner ℂ (H ψ) (A ψ)).im) := by
    rw [commutator_expectation H A hH hA]
    simp [Complex.mul_re, reverse]
    ring
  rw [derivativeValue, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← fluctuation_cross_im H A hH hA, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)) (by norm_num)

/-- A real-time expectation satisfies the Mandelstam–Tamm speed bound at each Schrödinger step. -/
theorem real_time_expectation_bound (H A : E →L[ℂ] E)
    (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric)
    (ψ : ℝ → E) (t : ℝ) (evolution : HasDerivAt ψ ((-Complex.I) • H (ψ t)) t) :
    |deriv (fun s => expectation A (ψ s)) t| ≤
      2 * ‖fluctuation H (ψ t)‖ * ‖fluctuation A (ψ t)‖ := by
  rw [(hasDerivAt_expectation H A hH hA ψ t evolution).deriv]
  exact expectation_drift_le H A hH hA (ψ t)

end HilbertModel

end Qatlib.Concepts.Annealing.TunnelingObservableBound
