/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Transforms.PolynomialCalc.RegularQet.SignalFactorization
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.CoordinateFiber
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Quantum eigenvalue transformation by compression of powers

Substituting a unitary for the scalar signal yields a one-qubit controlled-unitary word.
Compressing its signal block through an isometric frame gives a true matrix polynomial
in the exact power-regular case. Approximate regularity gives a coefficient-weighted
operator-norm estimate. The resulting degree-only constant is the square root of
`1² + ⋯ + n²`. The power-regularity hypothesis follows [AnLiTangXiong2026],
Definition A.1 ([arXiv](https://arxiv.org/abs/2608.27028v1)). The finite sum retains
the last term, which matters even for a single query in the error bound of Theorem A.3.
Counts are in the controlled-oracle model with a supplied power-regular unitary.
-/

namespace Qatlib.Concepts.PolynomialCalc.RegularQet.PowerCompression

open Matrix Polynomial
open Qatlib.Concepts.PolynomialCalc.RegularQet.SignalFactorization
open Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.Execution.WorkspaceCP
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

variable {H S : Type*} [Fintype H] [DecidableEq H] [Fintype S] [DecidableEq S]

/-- The controlled signal on the first branch, in two-by-two block form. -/
def controlledSignal (U : Matrix H H ℂ) : Matrix (Fin 2) (Fin 2) (Matrix H H ℂ) :=
  diagonal ![U, 1]

/-- Entrywise evaluation of the polynomial word at the matrix signal, with blocks
flattened onto the product of the qubit and signal registers. -/
def realize {n : ℕ} (w : Word n) (U : Matrix H H ℂ) :
    Matrix (Fin 2 × H) (Fin 2 × H) ℂ :=
  compRingEquiv (Fin 2) H ℂ ((aeval U).toRingHom.mapMatrix w.polynomialMatrix)

/-- Evaluating a scalar rotation entry lifts it to a scalar multiple of identity. -/
private theorem eval_rotation (r : Rotation) (U : Matrix H H ℂ) :
    (aeval U).toRingHom.mapMatrix (r.matrix.map C) =
      (algebraMap ℂ (Matrix H H ℂ)).mapMatrix r.matrix := by
  ext i j : 1
  exact aeval_C U (r.matrix i j)

/-- A word step multiplies by a lifted rotation and one controlled signal. -/
theorem realize_step {n : ℕ} (r : Rotation) (w : Word n) (U : Matrix H H ℂ) :
    realize (.step r w) U =
      compRingEquiv (Fin 2) H ℂ
        ((algebraMap ℂ (Matrix H H ℂ)).mapMatrix r.matrix) *
      compRingEquiv (Fin 2) H ℂ (controlledSignal U) * realize w U := by
  have hX : (aeval U).toRingHom.mapMatrix (!![X, 0; 0, 1] :
      Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) = controlledSignal U := by
    ext i j k l : 2
    fin_cases i <;> fin_cases j <;> simp [controlledSignal]
  simp only [realize, Word.polynomialMatrix, map_mul, hX, eval_rotation]

/-- Adjoint preserves the block-flattening equivalence. -/
private theorem adjoint_comp {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix (Fin 2) (Fin 2) (Matrix I I ℂ)) :
    (compRingEquiv (Fin 2) I ℂ M)ᴴ = compRingEquiv (Fin 2) I ℂ Mᴴ :=
  conjTranspose_comp' M

/-- Lifting scalar rotation entries to scalar multiples of the identity preserves
the unitary equation. -/
private theorem lift_rotation_unitary (r : Rotation) :
    (compRingEquiv (Fin 2) H ℂ ((algebraMap ℂ (Matrix H H ℂ)).mapMatrix r.matrix)) *
      (compRingEquiv (Fin 2) H ℂ ((algebraMap ℂ (Matrix H H ℂ)).mapMatrix r.matrix))ᴴ = 1 := by
  rw [adjoint_comp, ← map_mul, ← map_one (compRingEquiv (Fin 2) H ℂ)]
  congr 1
  have h : Function.Semiconj (algebraMap ℂ (Matrix H H ℂ)) star star := by
    intro z
    simp [Algebra.algebraMap_eq_smul_one]
  change r.matrix.map (algebraMap ℂ (Matrix H H ℂ)) *
    (r.matrix.map (algebraMap ℂ (Matrix H H ℂ)))ᴴ = 1
  rw [← conjTranspose_map _ h]
  change (algebraMap ℂ (Matrix H H ℂ)).mapMatrix r.matrix *
    (algebraMap ℂ (Matrix H H ℂ)).mapMatrix r.matrixᴴ = 1
  rw [← map_mul, r.matrix_unitary, map_one]

/-- The direct sum of the unitary signal and the identity is unitary. -/
private theorem controlled_unitary (U : Matrix H H ℂ) (hU : U * Uᴴ = 1) :
    compRingEquiv (Fin 2) H ℂ (controlledSignal U) *
      (compRingEquiv (Fin 2) H ℂ (controlledSignal U))ᴴ = 1 := by
  rw [adjoint_comp, ← map_mul, ← map_one (compRingEquiv (Fin 2) H ℂ)]
  congr 1
  change diagonal ![U, 1] * (diagonal ![U, 1])ᴴ = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i
  · exact hU
  · simp

/-- Multiplying matrices satisfying the unitary equation preserves it. -/
private theorem mul_unitary {I : Type*} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}
    (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) : (A * B) * (A * B)ᴴ = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, one_mul, hA]

/-- The realized signal word is a unitary on the qubit and ambient registers. -/
theorem realize_unitary {n : ℕ} (w : Word n) {U : Matrix H H ℂ} (hU : U * Uᴴ = 1) :
    realize w U * (realize w U)ᴴ = 1 := by
  induction w with
  | rotation r =>
    rw [realize, Word.polynomialMatrix, eval_rotation]
    exact lift_rotation_unitary r
  | step r w ih =>
    rw [realize_step]
    exact mul_unitary (mul_unitary (lift_rotation_unitary r) (controlled_unitary U hU)) ih

/-- Compression of the `k`th power of the unitary differs from the corresponding target
power by at most `k * ε`, in the operator norm induced by the Euclidean vector norm. -/
def IsPowerRegular (E : Matrix H S ℂ) (U : Matrix H H ℂ) (A : Matrix S S ℂ)
    (n : ℕ) (ε : ℝ) : Prop :=
  ∀ k ≤ n, ‖compress E (U ^ k) E - A ^ k‖ ≤ (k : ℝ) * ε

/-- Embed the signal frame into the first branch of the qubit register. -/
def wordFrame (E : Matrix H S ℂ) : Matrix (Fin 2 × H) S ℂ :=
  encodingFiber (0 : Fin 2) * E

omit [Fintype S] in
/-- The frame for the word is an isometry whenever the original frame is. -/
theorem wordFrame_isometry {E : Matrix H S ℂ} (hE : Eᴴ * E = 1) :
    (wordFrame E)ᴴ * wordFrame E = 1 := by
  let F := encodingFiber (I := H) (0 : Fin 2)
  have hf : Fᴴ * F = 1 := encodingFiber_isIsometry (I := H) (0 : Fin 2)
  change (F * E)ᴴ * (F * E) = _
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Fᴴ, hf, Matrix.one_mul, hE]

omit [Fintype S] [DecidableEq S] in
/-- Compressing the realized word through the embedded frame is the original
frame compression of the matrix polynomial. -/
theorem compress_realize {n : ℕ} (w : Word n) (E : Matrix H S ℂ) (U : Matrix H H ℂ)
    (P : Polynomial ℂ) (hw : w.polynomialMatrix 0 0 = P) :
    compress (wordFrame E) (realize w U) (wordFrame E) = compress E (aeval U P) E := by
  have hc : compress (encodingFiber (I := H) (0 : Fin 2)) (realize w U) (encodingFiber 0) =
      aeval U P := by
    ext i j : 1
    rw [compress_encodingFiber_eq]
    change (aeval U (w.polynomialMatrix 0 0)) i j = _
    rw [hw]
  rw [← hc]
  simp only [wordFrame, conjTranspose_mul, Matrix.mul_assoc, compress]

/-- Bounded-degree evaluation is the finite sum of scalar multiples of matrix powers. -/
private theorem eval_eq_bounded_sum {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (P : Polynomial ℂ) (n : ℕ) (hp : P.natDegree ≤ n) :
    aeval B P = ∑ k ∈ Finset.range (n + 1), P.coeff k • B ^ k := by
  rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℂ _) (Nat.lt_succ_of_le hp)]
  simp only [Algebra.smul_def]

/-- In the power-regular model the error of the actual matrix polynomial is at most
the sum of the individual power errors weighted by the coefficient moduli. -/
theorem polynomial_error_le_weighted_sum (E : Matrix H S ℂ) (U : Matrix H H ℂ)
    (A : Matrix S S ℂ) (P : Polynomial ℂ) (n : ℕ) (ε : ℝ) (hp : P.natDegree ≤ n)
    (hreg : IsPowerRegular E U A n ε) :
    ‖compress E (aeval U P) E - aeval A P‖ ≤
      (∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ * (k : ℝ)) * ε := by
  rw [eval_eq_bounded_sum U P n hp, eval_eq_bounded_sum A P n hp]
  simp only [compress, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← Finset.sum_sub_distrib, ← smul_sub, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hreg k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (norm_nonneg _)

/-- The degree-only factor in the power-regular error bound. -/
def errorFactor (n : ℕ) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2)

/-- The error factor is the square root of the finite sum-of-squares formula. -/
theorem errorFactor_eq (n : ℕ) :
    errorFactor n = Real.sqrt ((n : ℝ) * (n + 1) * (2 * n + 1) / 6) := by
  unfold errorFactor
  congr 1
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- A degree-bounded unit-circle contractive polynomial admits a unitary implementation
with exactly `n` controlled queries and operator-norm error at most `errorFactor n * ε`.
The target can be a nonnormal square matrix of any finite dimension. -/
theorem exists_regular_transform (E : Matrix H S ℂ) (U : Matrix H H ℂ) (A : Matrix S S ℂ)
    (P : Polynomial ℂ) (n : ℕ) (ε : ℝ) (hp : P.natDegree ≤ n)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1)
    (hE : Eᴴ * E = 1) (hU : U * Uᴴ = 1) (hε : 0 ≤ ε)
    (hreg : IsPowerRegular E U A n ε) :
    ∃ w : Word n, realize w U * (realize w U)ᴴ = 1 ∧
      (wordFrame E)ᴴ * wordFrame E = 1 ∧
      ‖compress (wordFrame E) (realize w U) (wordFrame E) - aeval A P‖ ≤ errorFactor n * ε := by
  obtain ⟨w, hw⟩ := exists_signal_word n P hp hb
  refine ⟨w, realize_unitary w hU, wordFrame_isometry hE, ?_⟩
  rw [compress_realize w E U P hw]
  refine (polynomial_error_le_weighted_sum E U A P n ε hp hreg).trans
    (mul_le_mul_of_nonneg_right ?_ hε)
  have hsq := sum_sq_norm_coeff_le_one P n hp hb
  have hsum : 0 ≤ ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
    (fun k => ‖P.coeff k‖) (fun k => (k : ℝ))).trans
      (mul_le_mul_of_nonneg_right hsq hsum)
  rw [one_mul, ← Real.sq_sqrt hsum] at hcs
  exact le_of_sq_le_sq hcs (Real.sqrt_nonneg _)

end

end Qatlib.Concepts.PolynomialCalc.RegularQet.PowerCompression
