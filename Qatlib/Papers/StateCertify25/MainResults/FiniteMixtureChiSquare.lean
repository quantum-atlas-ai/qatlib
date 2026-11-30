/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-!
# Chi-square divergence of finite mixtures of copy states

The finite-ensemble instance of [ODonnellWadhwa2025StateCertification], Lemma 4.3,
uses a single random label shared across all copies. The exact identities take
the real part after the complex power. The exponential bound uses real,
nonnegative pair overlaps, as in the paper's two-coordinate perturbation.

[arXiv:2507.06010v1](https://arxiv.org/abs/2507.06010v1)
-/

@[expose] public section

namespace Qatlib.Papers.StateCertify25

open scoped Kronecker

/-- Coordinates of the iterated tensor product, with a singleton empty product. -/
abbrev CopyIndex (d : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => d × CopyIndex d n

instance copyIndexFintype {d : Type*} [Fintype d] (n : ℕ) :
    Fintype (CopyIndex d n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs (Fintype (d × CopyIndex d n))

instance copyIndexDecidableEq {d : Type*} [DecidableEq d] (n : ℕ) :
    DecidableEq (CopyIndex d n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ n ih => exact inferInstanceAs (DecidableEq (d × CopyIndex d n))

/-- Matrix of the tensor power in the iterated product coordinates. -/
noncomputable def copyMatrix {d : Type*} (A : Matrix d d ℂ) :
    (n : ℕ) → Matrix (CopyIndex d n) (CopyIndex d n) ℂ
  | 0 => 1
  | n + 1 => A ⊗ₖ copyMatrix A n

variable {d t : Type*} [Fintype d] [Fintype t]

/-- Weighted mixture obtained by drawing one label and preparing all copies of its state. -/
noncomputable def copyMixture (p : t → ℝ) (ρ : t → Matrix d d ℂ) (n : ℕ) :
    Matrix (CopyIndex d n) (CopyIndex d n) ℂ :=
  ∑ i, (p i : ℂ) • copyMatrix (ρ i) n

/-- The trace-form quantum chi-square divergence with an invertible reference state. -/
noncomputable def chiSquare [DecidableEq d] (A S : Matrix d d ℂ) : ℝ :=
  (S⁻¹ * A * A).trace.re - 1

/-- Taking a tensor power respects matrix multiplication. -/
private theorem copyMatrix_mul (A B : Matrix d d ℂ) (n : ℕ) :
    copyMatrix (A * B) n = copyMatrix A n * copyMatrix B n := by
  induction n with
  | zero => simp only [copyMatrix, mul_one]
  | succ n ih => simp only [copyMatrix, ih, Matrix.mul_kronecker_mul]

/-- Inverting the reference matrix commutes with forming tensor powers. -/
private theorem copyMatrix_inv [DecidableEq d] (S : Matrix d d ℂ) (n : ℕ) :
    copyMatrix S⁻¹ n = (copyMatrix S n)⁻¹ := by
  induction n with
  | zero => simp only [copyMatrix, inv_one]
  | succ n ih => simp only [copyMatrix, Matrix.inv_kronecker, ih]

/-- The trace of a tensor power is the corresponding scalar power of the trace. -/
private theorem trace_copyMatrix (A : Matrix d d ℂ) (n : ℕ) :
    (copyMatrix A n).trace = A.trace ^ n := by
  induction n with
  | zero => simp [copyMatrix]
  | succ n ih => simp only [copyMatrix, Matrix.trace_kronecker, ih, pow_succ']

variable [DecidableEq d]

/-- The finite mixture's chi-square divergence is the weighted moment of the
pairwise quantum overlaps, with two independent draws from the same weights. -/
theorem chiSquare_copyMixture_eq_pair_moment (p : t → ℝ) (ρ : t → Matrix d d ℂ)
    (S : Matrix d d ℂ) (n : ℕ) :
    chiSquare (copyMixture p ρ n) (copyMatrix S n) =
      (∑ i, ∑ j, p i * p j * (((S⁻¹ * ρ i * ρ j).trace) ^ n).re) - 1 := by
  unfold chiSquare copyMixture
  rw [← copyMatrix_inv]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← copyMatrix_mul, trace_copyMatrix]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For trace-one alternatives and an invertible trace-one reference, the pair
overlap equals one plus the overlap of the two perturbations. -/
theorem pair_overlap_eq_one_add_perturbation (S A B : Matrix d d ℂ)
    (hS : IsUnit S.det) (htS : S.trace = 1) (htA : A.trace = 1) (htB : B.trace = 1) :
    (S⁻¹ * A * B).trace = 1 + (S⁻¹ * (A - S) * (B - S)).trace := by
  have hleft := Matrix.nonsing_inv_mul S hS
  have hright := Matrix.mul_nonsing_inv S hS
  have hcross : (S⁻¹ * A * S).trace = A.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hright, one_mul]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, hleft, one_mul, hcross, htS, htA, htB]
  ring

/-- The finite Ingster–Suslina identity is bounded by the perturbation
exponential moment when the pair overlaps are real and nonnegative. -/
theorem chiSquare_copyMixture_le_exp (p : t → ℝ) (ρ : t → Matrix d d ℂ)
    (S : Matrix d d ℂ) (n : ℕ) (hp : ∀ i, 0 ≤ p i)
    (hS : IsUnit S.det) (htS : S.trace = 1) (htρ : ∀ i, (ρ i).trace = 1)
    (hre : ∀ i j, (S⁻¹ * ρ i * ρ j).trace.im = 0)
    (hnonneg : ∀ i j, 0 ≤ (S⁻¹ * ρ i * ρ j).trace.re) :
    chiSquare (copyMixture p ρ n) (copyMatrix S n) ≤
      (∑ i, ∑ j, p i * p j *
        Real.exp ((n : ℝ) * (S⁻¹ * (ρ i - S) * (ρ j - S)).trace.re)) - 1 := by
  rw [chiSquare_copyMixture_eq_pair_moment]
  apply sub_le_sub_right
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp i) (hp j))
  have hreal : ((S⁻¹ * ρ i * ρ j).trace.re : ℂ) = (S⁻¹ * ρ i * ρ j).trace :=
    Complex.ext (by simp) (by simp [hre i j])
  have hx := congrArg Complex.re (pair_overlap_eq_one_add_perturbation
    S (ρ i) (ρ j) hS htS (htρ i) (htρ j))
  simp only [Complex.add_re, Complex.one_re] at hx
  rw [← hreal, ← Complex.ofReal_pow, Complex.ofReal_re, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (hnonneg i j)
    (hx.le.trans (by simpa only [add_comm] using Real.add_one_le_exp _)) n

end Qatlib.Papers.StateCertify25
