/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SparseMarkov16.MainResults.Model.SparseMarkovModel
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorLeft
import Qatlib.Papers.QComplexity97.PrecisionModel.SparseOperator
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# First-order dilation of a single-jump Lindbladian

For the single-jump generator in Section 5.2 of
[Childs and Li](https://arxiv.org/abs/1611.05543v3), the two ancilla blocks of
the Euler dilation are `I - ε L†L / 2` and `√ε L`. Retaining the full Gram
matrix in the first block gives a quadratic Gram defect and a quadratic
error in the reference-amplified trace norm ([ChildsLi2016], Lemmas 5 and 6).

Equation (190) includes only the off-diagonal part of the Gram correction.
Indeed, a collision between two different permutation labels contributes to an
off-diagonal Gram entry: the labels are pairwise distinct on each column, and
each individual permutation is injective. For this choice of correction, the
Gram defect retains the first-order diagonal term.
The sparsity estimate uses
`Qatlib.Papers.QComplexity97.PrecisionModel.sparse_opNorm_le` to express both
bounds in terms of row and column sparsity and a uniform entry bound. Efficient
sparse implementation and comparison with the exact time exponential remain open.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.SparseMarkov16.MainResults.Model
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.RefTraceError

namespace Qatlib.Papers.SparseMarkov16.MainResults.EulerDilation

/-- Stack two system matrices in orthogonal ancilla coordinates. -/
def stackBlocks {N : ℕ} (A B : Op N) : Matrix (Fin N × Fin 2) (Fin N) ℂ :=
  Matrix.of fun i j => if i.2 = 0 then A i.1 j else B i.1 j

/-- The Gram matrix of the stacked dilation is the sum of the two block Grams. -/
private theorem stack_gram {N : ℕ} (A B : Op N) :
    (stackBlocks A B)ᴴ * stackBlocks A B = Aᴴ * A + Bᴴ * B := by
  ext i j
  simp [stackBlocks, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.sum_add_distrib]

/-- The half-step correction built from the full jump Gram matrix. -/
def gramCorrection {N : ℕ} (ε : ℝ) (L : Op N) : Op N :=
  ((ε / 2 : ℝ) : ℂ) • (Lᴴ * L)

/-- The two-block first-order dilation with the full Gram correction. -/
def eulerDilation {N : ℕ} (ε : ℝ) (L : Op N) : Matrix (Fin N × Fin 2) (Fin N) ℂ :=
  stackBlocks (1 - gramCorrection ε L) ((Real.sqrt ε : ℂ) • L)

/-- The reduced map obtained by tracing out the two ancilla coordinates. -/
def eulerReduced {N : ℕ} (ε : ℝ) (L ρ : Op N) : Op N :=
  PartialTrace (eulerDilation ε L * ρ * (eulerDilation ε L)ᴴ)

/-- Tracing out the two ancilla coordinates sums the two conjugation terms. -/
private theorem partial_trace_stack {N : ℕ} (A B ρ : Op N) :
    PartialTrace (stackBlocks A B * ρ * (stackBlocks A B)ᴴ) = A * ρ * Aᴴ + B * ρ * Bᴴ := by
  ext i j
  simp [PartialTrace, stackBlocks, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first-order Euler step of the single-jump generator. -/
def eulerStep {N : ℕ} (ε : ℝ) (L ρ : Op N) : Op N :=
  ρ + (ε : ℂ) • jumpLindbladApply L ρ

/-- The correction is Hermitian because the step size is real. -/
private theorem correction_adjoint {N : ℕ} (ε : ℝ) (L : Op N) :
    (gramCorrection ε L)ᴴ = gramCorrection ε L := by
  simp [gramCorrection, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]

/-- The two factors of the square root in the jump block multiply to the step size. -/
private theorem sqrt_smul_mul_sqrt_smul {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (A B : Op N) :
    ((Real.sqrt ε : ℂ) • A) * ((Real.sqrt ε : ℂ) • B) = (ε : ℂ) • (A * B) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hε]

/-- With the full Gram correction, the Gram defect is exactly the square of the correction. -/
private theorem euler_gram_defect {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (L : Op N) :
    (eulerDilation ε L)ᴴ * eulerDilation ε L - 1 =
      gramCorrection ε L * gramCorrection ε L := by
  rw [eulerDilation, stack_gram, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    correction_adjoint, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    sqrt_smul_mul_sqrt_smul hε]
  simp only [sub_mul, mul_sub, one_mul, mul_one, gramCorrection, Complex.ofReal_div,
    Complex.ofReal_ofNat, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

/-- Equation (190) uses the off-diagonal jump Gram entries for the first block. -/
def offDiagonalCorrection {N : ℕ} (ε : ℝ) (L : Op N) : Op N :=
  gramCorrection ε L - Matrix.diagonal (Matrix.diag (gramCorrection ε L))

/-- The dilation with the diagonal correction omitted, as in equation (190). -/
def offDiagonalDilation {N : ℕ} (ε : ℝ) (L : Op N) : Matrix (Fin N × Fin 2) (Fin N) ℂ :=
  stackBlocks (1 - offDiagonalCorrection ε L) ((Real.sqrt ε : ℂ) • L)

/-- Omitting the diagonal correction leaves a first-order diagonal in the Gram defect. -/
theorem off_diagonal_dilation_gram_defect {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (L : Op N) :
    (offDiagonalDilation ε L)ᴴ * offDiagonalDilation ε L - 1 =
      (ε : ℂ) • Matrix.diagonal (Matrix.diag (Lᴴ * L)) +
        offDiagonalCorrection ε L * offDiagonalCorrection ε L := by
  have hd : (Matrix.diagonal (Matrix.diag (gramCorrection ε L)))ᴴ =
      Matrix.diagonal (Matrix.diag (gramCorrection ε L)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (correction_adjoint ε L) i) i
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hc : (offDiagonalCorrection ε L)ᴴ = offDiagonalCorrection ε L := by
    rw [offDiagonalCorrection, Matrix.conjTranspose_sub, correction_adjoint, hd]
  rw [offDiagonalDilation, stack_gram, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    hc, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    sqrt_smul_mul_sqrt_smul hε]
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  generalize offDiagonalCorrection ε L * offDiagonalCorrection ε L = Q
  simp only [offDiagonalCorrection, gramCorrection, Matrix.diag_smul, Matrix.diagonal_smul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  module

/-- The spectral norm of the corrected Gram defect is exactly `ε² ‖L‖⁴ / 4`. -/
theorem euler_gram_defect_norm {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (L : Op N) :
    ‖(eulerDilation ε L)ᴴ * eulerDilation ε L - 1‖ = (ε / 2) ^ 2 * ‖L‖ ^ 4 := by
  let C := gramCorrection ε L
  calc
    _ = ‖Cᴴ * C‖ := by rw [euler_gram_defect hε, correction_adjoint ε L]
    _ = ‖C‖ * ‖C‖ := Matrix.l2_opNorm_conjTranspose_mul_self C
    _ = _ := by
      simp only [C, gramCorrection, norm_smul, Matrix.l2_opNorm_conjTranspose_mul_self,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
      ring

/-- The reduced map minus the Euler step is conjugation by the Gram correction. -/
theorem euler_reduced_sub_step {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (L ρ : Op N) :
    eulerReduced ε L ρ - eulerStep ε L ρ =
      gramCorrection ε L * ρ * (gramCorrection ε L)ᴴ := by
  have hj : ((Real.sqrt ε : ℂ) • L) * ρ * ((Real.sqrt ε : ℂ) • L)ᴴ =
      (ε : ℂ) • (L * ρ * Lᴴ) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
      sqrt_smul_mul_sqrt_smul hε]
  rw [eulerReduced, eulerDilation, partial_trace_stack, hj, eulerStep, jumpLindbladApply,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, correction_adjoint]
  simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc,
    gramCorrection, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  module

/-- The quadratic trace-norm estimate is uniform in the reference dimension and input. -/
theorem euler_reduced_diamond_close {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (L : Op N) :
    DiamondClose ((ε / 2) ^ 2 * ‖L‖ ^ 4) (eulerReduced ε L) (eulerStep ε L) := by
  intro r X
  let C := gramCorrection ε L
  have hdiff : tensorImage (eulerReduced ε L) r X - tensorImage (eulerStep ε L) r X =
      tensorLeft (conjBranch C) X := by
    ext i j
    exact congrFun (congrFun (euler_reduced_sub_step hε L
      (fun a b => X (a, i.2) (b, j.2))) i.1) j.1
  rw [hdiff, tensorLeft_conjBranch]
  let A := TensorGate C (1 : Operator r)
  have hA : ‖A‖ ≤ ‖C‖ := by
    change ‖TensorGate C (1 : Operator r)‖ ≤ ‖C‖
    rw [l2_norm_tensorGate]
    apply mul_le_of_le_one_right (norm_nonneg _)
    cases r with
    | zero => rw [Subsingleton.elim (1 : Operator 0) 0, norm_zero]; norm_num
    | succ r => rw [l2_norm_one_eq]
  change Matrix.traceNorm (A * X * Aᴴ) ≤ (ε / 2) ^ 2 * ‖L‖ ^ 4 * Matrix.traceNorm X
  calc
    Matrix.traceNorm (A * X * Aᴴ) ≤ Matrix.traceNorm (A * X) * ‖Aᴴ‖ :=
      Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
    _ ≤ (‖A‖ * Matrix.traceNorm X) * ‖A‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_right (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _)
        (norm_nonneg _)
    _ ≤ ‖C‖ * Matrix.traceNorm X * ‖C‖ :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right hA (Matrix.traceNorm_nonneg X)) hA
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Matrix.traceNorm_nonneg X))
    _ = (ε / 2) ^ 2 * ‖L‖ ^ 4 * Matrix.traceNorm X := by
      simp only [C, gramCorrection, norm_smul, Matrix.l2_opNorm_conjTranspose_mul_self,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
      ring

/-- Both corrected dilation bounds have the uniform constant `1/4` in
`ε² k⁴ B⁴` for a `k`-sparse jump with every entry of norm at most `B`. -/
theorem sparse_euler_dilation_bounds {N k : ℕ} {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (L : Op N) (hs : EntryDSparse k L) (hentry : ∀ i j, ‖L i j‖ ≤ B) :
    ‖(eulerDilation ε L)ᴴ * eulerDilation ε L - 1‖ ≤ (ε / 2) ^ 2 * (k * B) ^ 4 ∧
    DiamondClose ((ε / 2) ^ 2 * (k * B) ^ 4) (eulerReduced ε L) (eulerStep ε L) := by
  classical
  have hnorm : ‖L‖ ≤ k * B := by
    apply Qatlib.Papers.QComplexity97.PrecisionModel.sparse_opNorm_le L hB k hentry
    · intro i
      obtain ⟨s, hcard, hsupport⟩ := hs.1 i
      exact (Finset.card_le_card (fun _ hj => hsupport _ (Finset.mem_filter.mp hj).2)).trans hcard
    · intro j
      obtain ⟨s, hcard, hsupport⟩ := hs.2 j
      exact (Finset.card_le_card (fun _ hi => hsupport _ (Finset.mem_filter.mp hi).2)).trans hcard
  have hb : (ε / 2) ^ 2 * ‖L‖ ^ 4 ≤ (ε / 2) ^ 2 * (k * B) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 4) (sq_nonneg _)
  refine ⟨(euler_gram_defect_norm hε L).le.trans hb, ?_⟩
  intro r X
  exact (euler_reduced_diamond_close hε L r X).trans
    (mul_le_mul_of_nonneg_right hb (Matrix.traceNorm_nonneg X))

end Qatlib.Papers.SparseMarkov16.MainResults.EulerDilation
