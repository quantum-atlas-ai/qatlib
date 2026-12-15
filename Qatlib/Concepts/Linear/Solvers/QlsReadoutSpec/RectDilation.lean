/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.Pseudoinverse
public import Qatlib.Concepts.Execution.Machines.LocalMachine.LocalTransport.LeastSquaresOutputSpec

@[expose] public section

/-!
# Hermitian dilation of rectangular systems

The block matrix `hermitianDilation` embeds a rectangular matrix and its adjoint into a
Hermitian operator. Its pseudoinverse recovers the original least-squares vector from
`dilationInput`, with uniqueness at the minimum solution norm and a residual norm decomposition.
Related mathematical background is given in [HarrowHassidimLloyd2009].

## Main statements

* `hermitianDilation_pseudoinverse`: Block formula for the dilation pseudoinverse.
* `rectangular_dilation_reduction`: Existence of a dilation reduction.
* `rectangular_dilation_solution`: Least-squares and norm identities for the embedded solution.

## References

* [Harrow et al., 2009][HarrowHassidimLloyd2009]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.Postselection
namespace Qatlib.Concepts.QlsReadoutSpec.RectDilation
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The Hermitian block dilation with zero diagonal blocks and off-diagonal blocks `A` and its
conjugate transpose. -/
noncomputable def hermitianDilation {O I : Type} [Fintype O] [Fintype I]
    (A : Matrix O I ℂ) : Matrix (O ⊕ I) (O ⊕ I) ℂ :=
  Matrix.of fun p q =>
    match p, q with
    | Sum.inl _o, Sum.inl _o' => 0
    | Sum.inl o, Sum.inr i => A o i
    | Sum.inr i, Sum.inl o => star (A o i)
    | Sum.inr _i, Sum.inr _i' => 0

/-- The embedding of a right-hand side into the output summand, with zero coordinates in the
input summand. -/
noncomputable def dilationInput {O I : Type} [Fintype O] [Fintype I]
    (b : QState O) : QState (O ⊕ I) :=
  fun p =>
    match p with
    | Sum.inl o => b o
    | Sum.inr _ => 0

/-- A rectangular matrix and right-hand side forming the data of a Hermitian dilation reduction. -/
structure DilationReduction (O I : Type) where

  A : Matrix O I ℂ

  b : QState O

/-- The condition that the dilation is Hermitian and its pseudoinverse solution restricts on the
input summand to the original least-squares vector. -/
noncomputable def DilationReduction.ReducesAt {O I : Type} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (R : DilationReduction O I) : Prop :=
  (hermitianDilation R.A).IsHermitian ∧
    leastSquaresVector R.A R.b = fun i =>
      (matrixPseudoinverse (hermitianDilation R.A) *ᵥ dilationInput R.b) (Sum.inr i)

/-- The Hermitian dilation equals the block matrix with off-diagonal blocks `A` and `Aᴴ` and
zero diagonal blocks. -/
theorem hermitianDilation_eq_fromBlocks {O I : Type} [Fintype O] [Fintype I]
    (A : Matrix O I ℂ) :
    hermitianDilation A =
      Matrix.fromBlocks (0 : Matrix O O ℂ) A Aᴴ 0 := by
  ext p q
  rcases p with o | i <;> rcases q with o' | i'
  · simp [hermitianDilation, Matrix.fromBlocks]
  · simp [hermitianDilation, Matrix.fromBlocks]
  · simp [hermitianDilation, Matrix.fromBlocks]
  · simp [hermitianDilation, Matrix.fromBlocks]

/-- The dilation of every rectangular complex matrix is Hermitian. -/
theorem hermitianDilation_isHermitian {O I : Type} [Fintype O] [Fintype I]
    (A : Matrix O I ℂ) : (hermitianDilation A).IsHermitian := by
  show (hermitianDilation A)ᴴ = hermitianDilation A
  rw [hermitianDilation_eq_fromBlocks, Matrix.fromBlocks_conjTranspose]
  simp

/-- The pseudoinverse of the Hermitian dilation has zero diagonal blocks and off-diagonal blocks
given by the pseudoinverse and its conjugate transpose. -/
theorem hermitianDilation_pseudoinverse {O I : Type} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (A : Matrix O I ℂ) :
    matrixPseudoinverse (hermitianDilation A) =
      Matrix.fromBlocks 0 (matrixPseudoinverse A)ᴴ (matrixPseudoinverse A) 0 := by
  set P := matrixPseudoinverse A
  set B : Matrix (O ⊕ I) (O ⊕ I) ℂ := Matrix.fromBlocks 0 Pᴴ P 0
  have hMP1 : A * P * A = A := mul_matrixPseudoinverse_mul A
  have hMP2 : P * A * P = P := matrixPseudoinverse_mul_self A
  have hMP3 : (A * P)ᴴ = A * P := mul_matrixPseudoinverse_adjoint A
  have hMP4 : (P * A)ᴴ = P * A := matrixPseudoinverse_mul_adjoint A
  have hDB : hermitianDilation A * B =
      Matrix.fromBlocks (A * P : Matrix O O ℂ) 0 0 (P * A) := by
    rw [hermitianDilation_eq_fromBlocks, Matrix.fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · rw [← Matrix.conjTranspose_mul, hMP4, zero_mul, add_zero]
  have hBD : B * hermitianDilation A =
      Matrix.fromBlocks (A * P : Matrix O O ℂ) 0 0 (P * A) := by
    rw [hermitianDilation_eq_fromBlocks, Matrix.fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [← Matrix.conjTranspose_mul, hMP3, zero_mul, zero_add]
    · simp
    · simp
    · simp
  have hPAA : P * A * Aᴴ = Aᴴ := by
    have h2 : Aᴴ * Pᴴ = P * A := by rw [← Matrix.conjTranspose_mul, hMP4]
    calc P * A * Aᴴ = (Aᴴ * Pᴴ) * Aᴴ := by rw [← h2]
      _ = Aᴴ * (Pᴴ * Aᴴ) := Matrix.mul_assoc Aᴴ Pᴴ Aᴴ
      _ = (A * P * A)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      _ = Aᴴ := by rw [hMP1]
  have hAPP : A * P * Pᴴ = Pᴴ := by
    have h2 : Pᴴ * Aᴴ = A * P := by rw [← Matrix.conjTranspose_mul, hMP3]
    calc A * P * Pᴴ = (Pᴴ * Aᴴ) * Pᴴ := by rw [← h2]
      _ = Pᴴ * (Aᴴ * Pᴴ) := Matrix.mul_assoc Pᴴ Aᴴ Pᴴ
      _ = (P * A * P)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      _ = Pᴴ := by rw [hMP2]
  have hDBD : hermitianDilation A * B * hermitianDilation A = hermitianDilation A := by
    rw [hDB, hermitianDilation_eq_fromBlocks, Matrix.fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simpa using hMP1
    · simpa using hPAA
    · simp
  have hBDB : B * hermitianDilation A * B = B := by
    rw [hBD, Matrix.fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simpa using hAPP
    · simpa using hMP2
    · simp
  have hDBadj : (hermitianDilation A * B)ᴴ = hermitianDilation A * B := by
    rw [hDB, Matrix.fromBlocks_conjTranspose]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hMP3]
    · simp
    · simp
    · rw [hMP4]
  have hBDadj : (B * hermitianDilation A)ᴴ = B * hermitianDilation A := by
    rw [hBD, Matrix.fromBlocks_conjTranspose]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hMP3]
    · simp
    · simp
    · rw [hMP4]
  have hBuniq : B = matrixPseudoinverse (hermitianDilation A) :=
    matrixPseudoinverse_unique (hermitianDilation A) B hDBD hBDB hDBadj hBDadj
  exact hBuniq.symm

/-- Every rectangular system possesses dilation-reduction data with the same matrix and
right-hand side satisfying `DilationReduction.ReducesAt`. See [Harrow et al., non-Hermitian
reduction][HarrowHassidimLloyd2009]. -/
theorem rectangular_dilation_reduction :
    ∀ (O I : Type) [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
      (A : Matrix O I ℂ) (b : QState O),
      ∃ R : DilationReduction O I, R.A = A ∧ R.b = b ∧ R.ReducesAt := by
  intro O I _ _ _ _ A b
  refine ⟨⟨A,b⟩,rfl,rfl,?_⟩
  change (hermitianDilation A).IsHermitian ∧ leastSquaresVector A b =
    fun i => (matrixPseudoinverse (hermitianDilation A) *ᵥ dilationInput b) (Sum.inr i)
  refine ⟨hermitianDilation_isHermitian A,?_⟩
  rw [hermitianDilation_pseudoinverse]
  funext i
  simp [Function.comp_def,dilationInput,Matrix.fromBlocks_mulVec,leastSquaresVector]

/-- The dilation pseudoinverse applied to the embedded right-hand side equals zero on the output
summand and the least-squares vector on the input summand. The latter is unique among
least-squares vectors with its norm and satisfies the stated zero-overlap and residual norm
identities. -/
theorem rectangular_dilation_solution {O I : Type} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (A : Matrix O I ℂ) (b : QState O) :
    (hermitianDilation A).IsHermitian ∧
    matrixPseudoinverse (hermitianDilation A) *ᵥ dilationInput b =
      Sum.elim (0 : QState O) (leastSquaresVector A b) ∧
    IsEuclideanLeastSquares A b (leastSquaresVector A b) ∧
    (∀ y : QState I, IsEuclideanLeastSquares A b y →
      ‖stateVector y‖ = ‖stateVector (leastSquaresVector A b)‖ → y = leastSquaresVector A b) ∧
    (leastSquaresOverlap A b = 0 ↔ leastSquaresVector A b = 0) ∧
    ‖stateVector b‖^2 = (leastSquaresOverlap A b)^2 +
      ‖stateVector (A *ᵥ leastSquaresVector A b - b)‖^2 := by
  refine ⟨hermitianDilation_isHermitian A,?_,
    (leastSquares_minimum_residual_and_norm A b).1,
    (leastSquares_minimum_residual_and_norm A b).2,
    (leastSquares_overlap_and_zero A b).2.1,
    (leastSquares_overlap_and_zero A b).2.2.2⟩
  rw [hermitianDilation_pseudoinverse]
  ext i
  cases i <;> simp [Function.comp_def,dilationInput,Matrix.fromBlocks_mulVec,leastSquaresVector]
  change ((matrixPseudoinverse A)ᴴ *ᵥ (0 : QState I)) _ = 0
  rw [Matrix.mulVec_zero]
  rfl

end Qatlib.Concepts.QlsReadoutSpec.RectDilation
