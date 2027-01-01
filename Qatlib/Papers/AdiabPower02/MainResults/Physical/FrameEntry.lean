/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ErasedCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Instantaneous matrix entries and the retained corner

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}
open Crossing
variable {V : Type} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}


namespace Erasure

/-- Expression of an operator in the tensor eigenbasis of the unperturbed field. -/
def conjugate (s : ℝ) (M : Matrix (Reg n) (Reg n) ℂ) :=
  (Hamming.frame n s)ᴴ * M * Hamming.frame n s

/-- The exact matrix A introduced in Section 7.2. -/
def matrixA (f : Reg n → ℝ) (s : ℝ) := conjugate s (Hamming.path f s)

/-- Matrix B after rotating the decoupled field into the same instantaneous basis. -/
def matrixB (f : Reg n → ℝ) (s : ℝ) := conjugate s (liftReal (pathB f s))

/-- The first column of the instantaneous unitary is the retained direction. -/
theorem first_column (s : ℝ) (x : Reg n) :
    Hamming.frame n s x (ZeroStr n) = (trialVector n s x : ℂ) :=
  (coordinate s x).symm

/-- Hermiticity holds for both conjugated operators. -/
theorem symmetric_frame {M : Matrix (Reg n) (Reg n) ℂ} (h : M.IsHermitian) (s : ℝ) :
    (conjugate s M).IsHermitian := by
  unfold conjugate Matrix.IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.eq,mul_assoc]

/-- The corner of the conjugated matrix is the physical Rayleigh quotient. -/
theorem diagonal_entry (L : Matrix (Reg n) (Reg n) ℝ) (s : ℝ) :
    conjugate s (liftReal L) (ZeroStr n) (ZeroStr n) =
      (qform L (trialVector n s) : ℂ) := by
  rw [conjugate, mul_assoc]
  simp only [Matrix.mul_apply, conjTranspose_apply,first_column, liftReal, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Complex.star_def,Complex.conj_ofReal, qform,
    mulVec_apply_eq_sum, dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]

/-- Equality of the two retained diagonal entries before and after decoupling. -/
theorem retained (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    matrixA f s (ZeroStr n) (ZeroStr n) = (corner f s : ℂ) ∧
    matrixB f s (ZeroStr n) (ZeroStr n) = (corner f s : ℂ) := by
  constructor
  · rw [matrixA,path_eq,diagonal_entry]
    rfl
  · rw [matrixB,diagonal_entry,pathB, qform, isolated _ (trial_unit n hs),
      dotProduct_smul,smul_eq_mul,trial_unit n hs,mul_one]
    rfl

/-- In the new basis, B sends the fixed first basis vector to a scalar multiple of itself. -/
theorem columnB (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x : Reg n) :
    matrixB f s x (ZeroStr n) = (corner f s : ℂ) * (1 : Matrix (Reg n) (Reg n) ℂ) x (ZeroStr n) := by
  have he (i : Reg n) :
      (liftReal (pathB f s) * Hamming.frame n s) i (ZeroStr n) =
        (corner f s : ℂ) * Hamming.frame n s i (ZeroStr n) := by
    have h := congrArg Complex.ofReal (congrFun (isolated (field f s) (trial_unit n hs)) i)
    simpa only [mulVec_apply_eq_sum, pathB,corner,first_column, Matrix.mul_apply,liftReal,
      Matrix.map_apply,Complex.ofRealHom_eq_coe,Complex.ofReal_sum,Complex.ofReal_mul,
      Pi.smul_apply,smul_eq_mul] using h
  have hu := Matrix.mem_unitaryGroup_iff'.mp (Hamming.frame_unitary n hs)
  rw [Matrix.star_eq_conjTranspose] at hu
  rw [matrixB,conjugate,mul_assoc]
  conv_rhs => rw [← hu]
  simp only [Matrix.mul_apply,he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
