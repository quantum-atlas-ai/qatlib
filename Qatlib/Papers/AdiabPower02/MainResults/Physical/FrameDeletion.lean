/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.FrameEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact row and column deletion in the tensor basis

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

/-- The physical column has no component in the remaining tensor modes. -/
theorem orthogonal_columns (hs : s ∈ Icc (0:ℝ) 1) {x : Reg n} (hx : x ≠ ZeroStr n) :
    let v := fun i => (trialVector n s i : ℂ)
    ((Hamming.frame n s)ᴴ *ᵥ v) x = 0 ∧ (v ᵥ* Hamming.frame n s) x = 0 := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (Hamming.frame_unitary n hs)
  rw [Matrix.star_eq_conjTranspose] at hu
  have h1 := congrArg (fun M => M x (ZeroStr n)) hu
  have h2 := congrArg (fun M => M (ZeroStr n) x) hu
  constructor
  · simpa only [Matrix.mul_apply,first_column,Matrix.one_apply, hx,ite_false,
      mulVec_apply_eq_sum] using h1
  · simpa only [Matrix.mul_apply,conjTranspose_apply,first_column,Complex.star_def,
      Complex.conj_ofReal,Matrix.one_apply,hx.symm,ite_false,vecMul, dotProduct] using h2

/-- The conjugated difference is a pair of rank-one matrices. -/
theorem blocks (f : Reg n → ℝ) (s : ℝ) :
    let v := fun i => (trialVector n s i : ℂ)
    let r := fun i => (defect (field f s) (trialVector n s) i : ℂ)
    let U := Hamming.frame n s
    matrixA f s - matrixB f s =
      vecMulVec (Uᴴ *ᵥ r) (v ᵥ* U) + vecMulVec (Uᴴ *ᵥ v) (r ᵥ* U) := by
  dsimp only
  have e : liftReal (field f s) - liftReal (pathB f s) =
      vecMulVec (fun i => (defect (field f s) (trialVector n s) i : ℂ))
        (fun i => (trialVector n s i : ℂ)) +
      vecMulVec (fun i => (trialVector n s i : ℂ))
        (fun i => (defect (field f s) (trialVector n s) i : ℂ)) := by
    ext i j
    simp [liftReal,pathB,erased,coupling,vecMulVec_apply]
  rw [matrixA,matrixB,conjugate,conjugate,path_eq,← Matrix.sub_mul,← Matrix.mul_sub,e,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,Matrix.vecMulVec_mul]

/-- All entries in the full complementary block are unchanged. -/
theorem untouched (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) {x y : Reg n}
    (hx : x ≠ ZeroStr n) (hy : y ≠ ZeroStr n) : matrixB f s x y = matrixA f s x y := by
  apply Eq.symm
  apply sub_eq_zero.mp
  change (matrixA f s - matrixB f s) x y = 0
  rw [blocks, Matrix.add_apply, vecMulVec_apply, vecMulVec_apply,
    (orthogonal_columns hs hx).1, (orthogonal_columns hs hy).2]
  ring

/-- Pointwise identification of the matrix on page 9, including the corner. -/
theorem deletion (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x y : Reg n) :
    matrixB f s x y =
    if x = ZeroStr n ↔ y = ZeroStr n then matrixA f s x y else 0 := by
  by_cases hx : x = ZeroStr n <;> by_cases hy : y = ZeroStr n
  · subst x y
    simp only [iff_self,ite_true,(retained f hs).1,(retained f hs).2]
  · subst x
    have h : (matrixB f s).IsHermitian := symmetric_frame (lift_hermitian (hermitianB f s)) s
    have e := h.apply (ZeroStr n) y
    rw [columnB f hs] at e
    simpa [hy] using e.symm
  · subst y
    simp [columnB f hs,hx]
  · simp [hx,hy,untouched f hs hx hy]

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
