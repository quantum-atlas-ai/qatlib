/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor insertions for a quadratic Carleman lift

Words of length `j` index the product basis of the full degree-`j` tensor power.
The sum of insertions of a rectangular local coefficient acts on every possible
consecutive group of input factors, leaving all other factors unchanged. The
operator norm bounds use Euclidean norms on both tensor powers.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Qatlib.Concepts.CarlemanODE.DissipLift

/-- Product-basis indices of the degree-`j` tensor power. The degree-zero basis is a singleton. -/
abbrev TensorWord (ι : Type*) (j : ℕ) := Fin j → ι

/-- Split a basis word into a prefix and a suffix. -/
def splitWord (ι : Type*) (p q : ℕ) :
    TensorWord ι (p + q) ≃ TensorWord ι p × TensorWord ι q :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl ι)).trans
    (Equiv.sumArrowEquivProdArrow (Fin p) (Fin q) ι)

/-- Split off the first factor of a nonempty basis word. -/
def headTail (ι : Type*) (j : ℕ) : TensorWord ι (j + 1) ≃ ι × TensorWord ι j where
  toFun w := (w 0, fun i => w i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv w := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  right_inv x := by simp

variable {ι : Type*} [DecidableEq ι]

/-- Insert a local map in the first group and act as identity on a suffix of length `j`. -/
def firstInsertion {p q : ℕ} (A : Matrix (TensorWord ι p) (TensorWord ι q) ℂ) (j : ℕ) :
    Matrix (TensorWord ι (p + j)) (TensorWord ι (q + j)) ℂ :=
  (A ⊗ₖ (1 : Matrix (TensorWord ι j) (TensorWord ι j) ℂ)).submatrix
    (splitWord ι p j) (splitWord ι q j)

/-- Sum the `j + 1` insertions of a local map with `j` spectator factors. -/
def tensorInsertions {p q : ℕ} (A : Matrix (TensorWord ι p) (TensorWord ι q) ℂ) :
    (j : ℕ) → Matrix (TensorWord ι (p + j)) (TensorWord ι (q + j)) ℂ
  | 0 => A
  | j + 1 => firstInsertion A (j + 1) +
      ((1 : Matrix ι ι ℂ) ⊗ₖ tensorInsertions A j).submatrix
        (headTail ι (p + j)) (headTail ι (q + j))

variable [Fintype ι]

/-- The Kronecker product preserves subtraction in its left operand. -/
private theorem sub_kron {m n k l : Type*} (A B : Matrix m n ℂ) (C : Matrix k l ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext i j
  simp [sub_mul]

/-- The Kronecker product preserves subtraction in its right operand. -/
private theorem kron_sub {m n k l : Type*} (A : Matrix m n ℂ) (B C : Matrix k l ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp [mul_sub]

/-- The Euclidean operator norm bound is equivalent to a Loewner bound on the Gram matrix. -/
private theorem opNorm_le_iff_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ Aᴴ * A ≤ ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have hpos : 0 ≤ Aᴴ * A :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
  have h := CStarAlgebra.norm_le_iff_le_algebraMap (Aᴴ * A) (sq_nonneg r) hpos
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two] at h
  rw [IsScalarTower.algebraMap_apply ℝ ℂ (Matrix n n ℂ),
    Algebra.algebraMap_eq_smul_one] at h
  exact (sq_le_sq₀ (norm_nonneg A) hr).symm.trans h

/-- Reindexing a rectangular matrix by row and column bijections preserves an operator-norm bound. -/
theorem norm_submatrix_equiv_le {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (A : Matrix m n ℂ) (e : m' ≃ m) (f : n' ≃ n) :
    ‖A.submatrix e f‖ ≤ ‖A‖ := by
  apply (opNorm_le_iff_gram _ (norm_nonneg A)).mpr
  have h := Matrix.le_iff.mp ((opNorm_le_iff_gram A (norm_nonneg A)).mp le_rfl)
  apply Matrix.le_iff.mpr
  simpa only [Matrix.submatrix_sub, Matrix.submatrix_smul, Matrix.submatrix_one_equiv,
    Pi.sub_apply, Pi.smul_apply, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix]
    using h.submatrix f

/-- Tensoring a rectangular operator with an identity on the right does not increase its norm. -/
private theorem opNorm_kronecker_one_le {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℂ) : ‖A ⊗ₖ (1 : Matrix k k ℂ)‖ ≤ ‖A‖ := by
  apply (opNorm_le_iff_gram _ (norm_nonneg A)).mpr
  have h := Matrix.le_iff.mp ((opNorm_le_iff_gram A (norm_nonneg A)).mp le_rfl)
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  apply Matrix.le_iff.mpr
  simpa only [sub_kron, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    using h.kronecker (Matrix.PosSemidef.one (n := k))

/-- Tensoring a rectangular operator with an identity on the left does not increase its norm. -/
private theorem opNorm_one_kronecker_le {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℂ) : ‖(1 : Matrix k k ℂ) ⊗ₖ A‖ ≤ ‖A‖ := by
  apply (opNorm_le_iff_gram _ (norm_nonneg A)).mpr
  have h := Matrix.le_iff.mp ((opNorm_le_iff_gram A (norm_nonneg A)).mp le_rfl)
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  apply Matrix.le_iff.mpr
  simpa only [kron_sub, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    using (Matrix.PosSemidef.one (n := k)).kronecker h

/-- Each tensor insertion contributes at most one copy of the local Euclidean operator norm. -/
theorem norm_tensor_insertions_le {p q : ℕ}
    (A : Matrix (TensorWord ι p) (TensorWord ι q) ℂ) (j : ℕ) :
    ‖tensorInsertions A j‖ ≤ (j + 1 : ℝ) * ‖A‖ := by
  induction j with
  | zero => simp [tensorInsertions]
  | succ j ih =>
    rw [tensorInsertions]
    refine (norm_add_le _ _).trans ?_
    have hfirst : ‖firstInsertion A (j + 1)‖ ≤ ‖A‖ :=
      (norm_submatrix_equiv_le _ _ _).trans (opNorm_kronecker_one_le _)
    have hrest :
        ‖((1 : Matrix ι ι ℂ) ⊗ₖ tensorInsertions A j).submatrix
          (headTail ι (p + j)) (headTail ι (q + j))‖ ≤ (j + 1 : ℝ) * ‖A‖ :=
      (norm_submatrix_equiv_le _ _ _).trans ((opNorm_one_kronecker_le _).trans ih)
    push_cast
    linarith

/-- If the Hermitian sum of a local square coefficient is bounded by `b I`, its tensor
insertion sum has Hermitian sum bounded by `(j + 1) b I`. -/
theorem tensor_insertions_add_adjoint_le {p : ℕ}
    (A : Matrix (TensorWord ι p) (TensorWord ι p) ℂ) {b : ℝ}
    (hA : A + Aᴴ ≤ (b : ℂ) • 1) (j : ℕ) :
    tensorInsertions A j + (tensorInsertions A j)ᴴ ≤
      (((j + 1 : ℝ) * b : ℝ) : ℂ) • 1 := by
  induction j with
  | zero => simpa [tensorInsertions] using hA
  | succ j ih =>
    have h₁ : firstInsertion A (j + 1) + (firstInsertion A (j + 1))ᴴ ≤ (b : ℂ) • 1 := by
      apply Matrix.le_iff.mpr
      simpa only [firstInsertion, sub_kron, Matrix.add_kronecker,
        Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.submatrix_sub,
        Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_one_equiv,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.conjTranspose_submatrix,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        using ((Matrix.le_iff.mp hA).kronecker Matrix.PosSemidef.one).submatrix
          (splitWord ι p (j + 1))
    let B := ((1 : Matrix ι ι ℂ) ⊗ₖ tensorInsertions A j).submatrix
      (headTail ι (p + j)) (headTail ι (p + j))
    have h₂ : B + Bᴴ ≤ (((j + 1 : ℝ) * b : ℝ) : ℂ) • 1 := by
      apply Matrix.le_iff.mpr
      simpa only [B, kron_sub, Matrix.kronecker_add, Matrix.kronecker_smul,
        Matrix.one_kronecker_one, Matrix.submatrix_sub, Matrix.submatrix_add,
        Matrix.submatrix_smul, Matrix.submatrix_one_equiv, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, Matrix.conjTranspose_submatrix,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        using (Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp ih)).submatrix
          (headTail ι (p + j))
    change (firstInsertion A (j + 1) + B) + (firstInsertion A (j + 1) + B)ᴴ ≤ _
    rw [Matrix.conjTranspose_add, add_add_add_comm]
    convert add_le_add h₁ h₂ using 1
    rw [← add_smul]
    push_cast
    congr 1
    ring

end Qatlib.Concepts.CarlemanODE.DissipLift
