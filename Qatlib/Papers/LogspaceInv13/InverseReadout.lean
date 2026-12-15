/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Qatlib.Concepts.Execution.Cost.MeasuredSpace.TapeLedger
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Ideal inverse readout and measured workspace

[TaShma2013], §2 and §6.3, Theorems 6.3–6.4
([STOC 2013 paper](https://doi.org/10.1145/2488608.2488720)).
The Hermitian block reduction and signed ideal reciprocal rotation are
formalized algebraically. The final matrix error and workspace bounds take
per-entry accuracy and executed tape addresses as inputs. Phase estimation,
tomography, consistent rounding, and their space-uniform implementations
remain outside this proof.
-/

@[expose] public section

namespace Qatlib.Papers.LogspaceInv13.InverseReadout

open Qatlib.Concepts.MeasuredSpace.TapeLedger
open Matrix

noncomputable section

/-- The Hermitian block matrix used to reduce the general matrix problem. -/
def hermitianDilation {d : Type*} (A : Matrix d d ℂ) : Matrix (d ⊕ d) (d ⊕ d) ℂ :=
  Matrix.fromBlocks 0 A Aᴴ 0

/-- The block dilation is self-adjoint. -/
theorem hermitianDilation_conjTranspose {d : Type*} (A : Matrix d d ℂ) :
    (hermitianDilation A)ᴴ = hermitianDilation A := by
  simp [hermitianDilation, Matrix.fromBlocks_conjTranspose]

/-- The lower-left block of the inverse dilation is the original inverse. -/
theorem hermitianDilation_inverse {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hAB : A * B = 1) (hBA : B * A = 1) :
    hermitianDilation A * hermitianDilation Bᴴ = 1 ∧
      hermitianDilation Bᴴ * hermitianDilation A = 1 := by
  have hAdjAB : Bᴴ * Aᴴ = 1 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hAB
  have hAdjBA : Aᴴ * Bᴴ = 1 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hBA
  constructor
  · simp [hermitianDilation, Matrix.fromBlocks_multiply, hAB, hAdjBA, Matrix.fromBlocks_one]
  · simp [hermitianDilation, Matrix.fromBlocks_multiply, hBA, hAdjAB, Matrix.fromBlocks_one]

/-- The absolute eigenvalue promise for a Hermitian matrix with singular values in `[ζ, 1]`. -/
def WellConditioned {n : ℕ} (eigenvalues : Fin n → ℝ) (ζ : ℝ) : Prop :=
  0 < ζ ∧ ∀ i, ζ ≤ |eigenvalues i| ∧ |eigenvalues i| ≤ 1

/-- The signed reciprocal coordinates of the target inverse image in Equation (4). -/
def inverseCoordinates {n : ℕ} (eigenvalues : Fin n → ℝ) (α : Fin n → ℂ) (i : Fin n) : ℂ :=
  (↑((eigenvalues i)⁻¹) : ℂ) * α i

/-- The ideal success branch after the reciprocal rotation and uncomputation. -/
def successCoordinates {n : ℕ} (eigenvalues : Fin n → ℝ) (α : Fin n → ℂ)
    (scale : ℝ) (i : Fin n) : ℂ :=
  (↑(scale / eigenvalues i) : ℂ) * α i

/-- The squared norm of the success branch gives the ideal postselection mass. -/
def successMass {n : ℕ} (eigenvalues : Fin n → ℝ) (α : Fin n → ℂ) (scale : ℝ) : ℝ :=
  ∑ i, Complex.normSq (successCoordinates eigenvalues α scale i)

/-- The success branch is the target inverse image scaled by the rotation parameter. -/
theorem successCoordinates_eq {n : ℕ} (eigenvalues : Fin n → ℝ) (α : Fin n → ℂ)
    (scale : ℝ) (i : Fin n) :
    successCoordinates eigenvalues α scale i = (scale : ℂ) * inverseCoordinates eigenvalues α i := by
  simp [successCoordinates, inverseCoordinates, div_eq_mul_inv, mul_assoc]

/-- The ideal acceptance probability equals squared scale times squared inverse-image norm. -/
theorem successMass_eq {n : ℕ} (eigenvalues : Fin n → ℝ) (α : Fin n → ℂ) (scale : ℝ) :
    successMass eigenvalues α scale = scale ^ 2 * (∑ i, Complex.normSq (inverseCoordinates eigenvalues α i)) := by
  simp only [successMass, successCoordinates_eq, Complex.normSq_mul, Complex.normSq_ofReal,
    pow_two, Finset.mul_sum]

/-- The exact postselection mass determines the norm of the unnormalized inverse image. -/
theorem inverseNorm_eq_sqrt_mass {n : ℕ} (eigenvalues : Fin n → ℝ) (α : Fin n → ℂ)
    {scale : ℝ} (hscale : 0 < scale) :
    Real.sqrt (successMass eigenvalues α scale) / scale =
      Real.sqrt (∑ i, Complex.normSq (inverseCoordinates eigenvalues α i)) := by
  rw [successMass_eq, Real.sqrt_mul (sq_nonneg scale), Real.sqrt_sq hscale.le]
  field_simp

/-- The ideal success probability of the scale choice `ζ/2` is at least `ζ²/4`. -/
theorem successMass_ge {n : ℕ} {eigenvalues : Fin n → ℝ} {ζ : ℝ} (hspectrum : WellConditioned eigenvalues ζ)
    (α : Fin n → ℂ) (hnorm : (∑ i, Complex.normSq (α i)) = 1) :
    ζ ^ 2 / 4 ≤ successMass eigenvalues α (ζ / 2) := by
  have hnorm' : 1 ≤ ∑ i, Complex.normSq (inverseCoordinates eigenvalues α i) := by
    rw [← hnorm]
    apply Finset.sum_le_sum
    intro i _
    have hi : eigenvalues i ≠ 0 := by
      intro hz
      have hl := (hspectrum.2 i).1
      simp [hz] at hl
      exact (not_lt_of_ge hl) hspectrum.1
    have hs : (eigenvalues i) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hspectrum.2 i).2 2
    have hp : 0 < (eigenvalues i) ^ 2 := sq_pos_of_ne_zero hi
    have he : Complex.normSq (inverseCoordinates eigenvalues α i) =
        Complex.normSq (α i) / (eigenvalues i) ^ 2 := by
      rw [inverseCoordinates, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two,
        inv_pow, div_eq_mul_inv, mul_comm]
    rw [he, le_div_iff₀ hp]
    simpa using mul_le_mul_of_nonneg_left hs (Complex.normSq_nonneg (α i))
  rw [successMass_eq]
  calc
    ζ ^ 2 / 4 = (ζ / 2) ^ 2 * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm' (sq_nonneg _)

/-- Combining an estimated norm with a phase-aligned normalized entry
adds the norm-estimation and normalized-entry errors with these weights. -/
theorem rescaledEntry_error (estimatedNorm targetNorm : ℝ) (estimate target : ℂ) :
    ‖(estimatedNorm : ℂ) * estimate - (targetNorm : ℂ) * target‖ ≤
      |estimatedNorm - targetNorm| * ‖estimate‖ + |targetNorm| * ‖estimate - target‖ := by
  have he :
      (estimatedNorm : ℂ) * estimate - (targetNorm : ℂ) * target =
        (↑(estimatedNorm - targetNorm) : ℂ) * estimate + (targetNorm : ℂ) * (estimate - target) := by
    push_cast
    ring
  rw [he]
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
    norm_add_le ((↑(estimatedNorm - targetNorm) : ℂ) * estimate)
      ((targetNorm : ℂ) * (estimate - target))

/-- The entrywise absolute sum used to bound the total matrix error. -/
def entrywiseError {n : ℕ} (estimate target : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖estimate i j - target i j‖

/-- Entrywise precision `ε/n²` suffices for total entrywise absolute error at most `ε`. -/
theorem entrywiseError_le {n : ℕ} (hn : 0 < n) (estimate target : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) (h : ∀ i j, ‖estimate i j - target i j‖ ≤ ε / (n : ℝ) ^ 2) :
    entrywiseError estimate target ≤ ε := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    entrywiseError estimate target ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε / (n : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- A trace of streamed estimates meets the matrix accuracy and space targets
when its entry errors and actual measured-work addresses satisfy the stated bounds. -/
theorem streamed_inverse_bounds {n : ℕ} (hn : 0 < n)
    (estimate targetInverse : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (trace : List Step) (accuracyBits conditionBits c q : ℕ)
    (hentry : ∀ i j, ‖estimate i j - targetInverse i j‖ ≤ ε / (n : ℝ) ^ 2)
    (haddress : ∀ s ∈ trace,
      s.workspace.classicalCells ≤ c * precisionWidth n accuracyBits conditionBits ∧
      s.workspace.quantumCells ≤ q * precisionWidth n accuracyBits conditionBits) :
    entrywiseError estimate targetInverse ≤ ε ∧
      charge trace ≤ (c + q) * precisionWidth n accuracyBits conditionBits :=
  ⟨entrywiseError_le hn estimate targetInverse ε hentry,
    charge_le_width trace n accuracyBits conditionBits c q haddress⟩

end

end Qatlib.Papers.LogspaceInv13.InverseReadout
