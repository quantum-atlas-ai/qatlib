/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

@[expose] public section

/-!
# Positive matrix products and signed density generators

Positive Hadamard powers and the outer product of a single density diagonal are
positive semidefinite and have trace at most one. Real linear combinations have
operator and trace norm bounded by the coefficient L1 mass. These are the
generator estimates for the restricted polynomial in [ZhaoEtAl2019BayesDeepNet],
Theorem 1 of the [fixed preprint](https://arxiv.org/abs/1806.11463v3).
The power index counts multiplications beyond the first copy.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.DensityKernels.MatrixProducts

open Matrix Qatlib.Foundations.PureStateMath
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The positive entrywise power with exponent `k + 1`. -/
def schurPower {d : ℕ} (ρ : Operator d) : ℕ → Operator d
  | 0 => ρ
  | k + 1 => ρ ⊙ schurPower ρ k

/-- The Gram matrix of the diagonal of a single input matrix. For a density
operator the diagonal is real, giving entries `ρᵢᵢ ρⱼⱼ`. -/
def diagonalGram {d : ℕ} (ρ : Operator d) : Operator d :=
  Matrix.vecMulVec ρ.diag (star ρ.diag)

/-- The two permitted kinds of terms in the density polynomial. -/
inductive DensityProduct
  | schur (extraCopies : ℕ)
  | diagonal

/-- Evaluate a permitted product term on one density input. -/
def DensityProduct.eval {d : ℕ} (p : DensityProduct) (ρ : Operator d) : Operator d :=
  match p with
  | .schur k => schurPower ρ k
  | .diagonal => diagonalGram ρ

/-- The recursive Schur power agrees entrywise with the scalar power. -/
theorem schur_power_apply {d : ℕ} (ρ : Operator d) (k : ℕ) (i j : Fin d) :
    schurPower ρ k i j = ρ i j ^ (k + 1) := by
  induction k with
  | zero => simp [schurPower]
  | succ k ih => simp [schurPower, Matrix.hadamard_apply, ih, pow_succ']

/-- Positive Schur powers preserve positive semidefiniteness. -/
theorem schur_power_posSemidef {d : ℕ} {ρ : Operator d} (hρ : ρ.PosSemidef) (k : ℕ) :
    (schurPower ρ k).PosSemidef := by
  induction k with
  | zero => exact hρ
  | succ k ih => exact hρ.hadamard ih

/-- The diagonal Gram matrix is positive semidefinite. -/
theorem diagonal_gram_posSemidef {d : ℕ} (ρ : Operator d) :
    (diagonalGram ρ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- On a positive semidefinite input the Gram matrix is the ordinary same-input
diagonal outer product. -/
theorem diagonal_gram_apply {d : ℕ} {ρ : Operator d} (hρ : ρ.PosSemidef) (i j : Fin d) :
    diagonalGram ρ i j = ρ i i * ρ j j := by
  have h := congrArg (fun A : Operator d => A j j) hρ.isHermitian.eq
  simpa [diagonalGram, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply] using
    congrArg (fun z : ℂ => ρ i i * z) h

/-- Every permitted product term preserves positivity. -/
theorem product_posSemidef {d : ℕ} {ρ : Operator d} (hρ : ρ.PosSemidef) (p : DensityProduct) :
    (p.eval ρ).PosSemidef := by
  cases p with
  | schur k => exact schur_power_posSemidef hρ k
  | diagonal => exact diagonal_gram_posSemidef ρ

/-- The real part of the trace is the sum of the real diagonal entries. -/
private theorem trace_re_eq_sum {d : ℕ} (A : Operator d) :
    A.trace.re = ∑ i, (A i i).re :=
  map_sum Complex.reAddGroupHom (fun i => A i i) Finset.univ

/-- Every density diagonal entry is a real probability between zero and one. -/
theorem density_diagonal_probability {d : ℕ} {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (i : Fin d) : ρ i i = ((ρ i i).re : ℂ) ∧ 0 ≤ (ρ i i).re ∧ (ρ i i).re ≤ 1 := by
  have hreal (j : Fin d) := Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := j))
  have hsum : (∑ j, (ρ j j).re) = 1 := by
    rw [← trace_re_eq_sum, hρ.2, Complex.one_re]
  refine ⟨Complex.ext (by simp) (by simpa using (hreal i).2.symm), (hreal i).1, ?_⟩
  exact (Finset.single_le_sum (fun j _ => (hreal j).1) (Finset.mem_univ i)).trans_eq hsum

/-- The Hadamard product of two possibly different density operators is positive
semidefinite with trace norm at most one. -/
theorem hadamard_density_subnormalized {d : ℕ} {ρ σ : Operator d}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (ρ ⊙ σ).PosSemidef ∧ (ρ ⊙ σ).traceNorm ≤ 1 := by
  have hp := hρ.1.hadamard hσ.1
  refine ⟨hp, ?_⟩
  have ht : (ρ ⊙ σ).traceNorm = (ρ ⊙ σ).trace.re := by
    simpa using congrArg Complex.re hp.traceNorm_eq_trace
  rw [ht, ← show ρ.trace.re = 1 from congrArg Complex.re hρ.2]
  simp only [trace_re_eq_sum, Matrix.hadamard_apply]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hi, hi₀, _⟩ := density_diagonal_probability hρ i
  obtain ⟨hj, _, hj₁⟩ := density_diagonal_probability hσ i
  rw [hi, hj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_of_le_one_right hi₀ hj₁

/-- The trace norm of each permitted density product is at most one. -/
theorem product_trace_norm_le_one {d : ℕ} {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (p : DensityProduct) : (p.eval ρ).traceNorm ≤ 1 := by
  have ht : (p.eval ρ).traceNorm = (p.eval ρ).trace.re := by
    simpa using congrArg Complex.re (product_posSemidef hρ.1 p).traceNorm_eq_trace
  rw [ht]
  have hsum := congrArg Complex.re hρ.2
  rw [← show ρ.trace.re = 1 from hsum]
  simp only [trace_re_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hi, hi₀, hi₁⟩ := density_diagonal_probability hρ i
  cases p with
  | schur k =>
    change (schurPower ρ k i i).re ≤ _
    rw [schur_power_apply, hi, ← Complex.ofReal_pow, Complex.ofReal_re, pow_succ]
    exact mul_le_of_le_one_left hi₀ (pow_le_one₀ hi₀ hi₁)
  | diagonal =>
    change (diagonalGram ρ i i).re ≤ _
    rw [diagonal_gram_apply hρ.1, hi, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_le_of_le_one_left hi₀ hi₁

/-- For a positive semidefinite matrix the largest eigenvalue is bounded by the
sum of the eigenvalues, so its Euclidean operator norm is at most its trace norm. -/
theorem op_norm_le_trace_norm_of_posSemidef {d : ℕ} {A : Operator d} (hA : A.PosSemidef) :
    ‖A‖ ≤ A.traceNorm := by
  let V : Operator d := hA.isHermitian.eigenvectorUnitary
  let eigenvalues : Fin d → ℂ := fun i => (hA.isHermitian.eigenvalues i : ℂ)
  have hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary.property
  have ht : A.traceNorm = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hA.isHermitian]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hA.eigenvalues_nonneg i)
  have hdiag : ‖Matrix.diagonal eigenvalues‖ ≤ A.traceNorm := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Matrix.traceNorm_nonneg _)]
    intro i
    simp only [eigenvalues, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hA.eigenvalues_nonneg i)]
    rw [ht]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hspec : A = V * Matrix.diagonal eigenvalues * Vᴴ := hA.isHermitian.spectral_theorem
  calc
    ‖A‖ = ‖V * Matrix.diagonal eigenvalues * Vᴴ‖ := congrArg (fun X : Operator d => ‖X‖) hspec
    _ = ‖Matrix.diagonal eigenvalues‖ := by
      change ‖V * Matrix.diagonal eigenvalues * star V‖ = _
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV),
        CStarRing.norm_mem_unitary_mul _ hV]
    _ ≤ A.traceNorm := hdiag

/-- A real coefficient times a permitted positive density product. -/
def weightedTerm {d : ℕ} (ρ : Operator d) (p : DensityProduct) (c : ℝ) : Operator d :=
  (c : ℂ) • p.eval ρ

/-- The generator obtained by summing the real weighted terms. -/
def densityGenerator {d m : ℕ} (ρ : Operator d) (p : Fin m → DensityProduct)
    (c : Fin m → ℝ) : Operator d :=
  ∑ j, weightedTerm ρ (p j) (c j)

/-- Each weighted term is Hermitian, including terms with negative coefficients. -/
theorem weighted_term_hermitian {d : ℕ} {ρ : Operator d} (hρ : ρ.PosSemidef)
    (p : DensityProduct) (c : ℝ) : (weightedTerm ρ p c).IsHermitian :=
  (product_posSemidef hρ p).isHermitian.smul (show IsSelfAdjoint (c : ℂ) by
    simp [IsSelfAdjoint])

/-- The real linear combination is a Hermitian generator. -/
theorem density_generator_hermitian {d m : ℕ} {ρ : Operator d} (hρ : ρ.PosSemidef)
    (p : Fin m → DensityProduct) (c : Fin m → ℝ) : (densityGenerator ρ p c).IsHermitian := by
  change (∑ j, weightedTerm ρ (p j) (c j))ᴴ = _
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (weighted_term_hermitian hρ (p j) (c j)).eq

/-- The operator norm of a weighted term is bounded by the absolute coefficient. -/
theorem weighted_term_op_norm_le {d : ℕ} {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (p : DensityProduct) (c : ℝ) : ‖weightedTerm ρ p c‖ ≤ |c| := by
  rw [weightedTerm, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    ((op_norm_le_trace_norm_of_posSemidef (product_posSemidef hρ.1 p)).trans
      (product_trace_norm_le_one hρ p)) (abs_nonneg _)

/-- The Euclidean operator norm of the generator is bounded by the coefficient L1 mass. -/
theorem density_generator_op_norm_le {d m : ℕ} {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (p : Fin m → DensityProduct) (c : Fin m → ℝ) :
    ‖densityGenerator ρ p c‖ ≤ ∑ j, |c j| :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => weighted_term_op_norm_le hρ (p j) (c j))

/-- The trace norm of the same generator is bounded by the coefficient L1 mass. -/
theorem density_generator_trace_norm_le {d m : ℕ} {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (p : Fin m → DensityProduct) (c : Fin m → ℝ) :
    (densityGenerator ρ p c).traceNorm ≤ ∑ j, |c j| := by
  classical
  unfold densityGenerator
  have h (s : Finset (Fin m)) :
      (∑ j ∈ s, weightedTerm ρ (p j) (c j)).traceNorm ≤ ∑ j ∈ s, |c j| := by
    induction s using Finset.induction_on with
    | empty => simp [Matrix.traceNorm_zero]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      apply (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ih)
      change (((c j : ℂ) • (p j).eval ρ)).traceNorm ≤ _
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (product_trace_norm_le_one hρ (p j)) (abs_nonneg (c j))
  exact h Finset.univ

end Qatlib.Concepts.DensityKernels.MatrixProducts
