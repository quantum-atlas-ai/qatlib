/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ExchangeNorm
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trace, spectral norm and Frobenius norm for A minus B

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

/-- The variance of the physical cost perturbation in the unperturbed state. -/
def variance (f : Reg n → ℝ) (s : ℝ) :=
  let r := defect (field f s) (trialVector n s)
  r ⬝ᵥ r

/-- The gap between the two displayed matrices is the conjugated coupling. -/
theorem subtract (f : Reg n → ℝ) (s : ℝ) :
    matrixA f s - matrixB f s = conjugate s
      (liftReal (coupling (field f s) (trialVector n s))) := by
  rw [matrixA,matrixB,path_eq,conjugate,conjugate,conjugate,← Matrix.sub_mul,← Matrix.mul_sub]
  congr 2
  ext i j
  simp [liftReal,pathB,erased]

/-- Cyclicity of trace removes the unitary coordinates from the positive square. -/
theorem trace_frame {M : Matrix (Reg n) (Reg n) ℂ} (h : M.IsHermitian)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ((conjugate s M)ᴴ * conjugate s M).trace = (M*M).trace := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Hamming.frame_unitary n hs)
  rw [Matrix.star_eq_conjTranspose] at hu
  rw [(symmetric_frame h s).eq, conjugate]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (Hamming.frame n s) (Hamming.frame n s)ᴴ,hu,Matrix.mul_one,
    Matrix.trace_mul_cycle]
  simp only [← Matrix.mul_assoc,hu,Matrix.one_mul]

/-- The squared Hilbert-Schmidt norm is the trace of the positive square. -/
theorem trace_difference (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    let D := matrixA f s - matrixB f s
    (Dᴴ * D).trace = 2 * (variance f s : ℂ) := by
  dsimp only
  rw [subtract,trace_frame (coupling_hermitian _ _) hs,trace_lift, squared_trace _ (trial_unit n hs)]
  simp [variance]

open scoped Matrix.Norms.L2Operator in
/-- In spectral norm the squared error is exactly the variance. -/
theorem operator (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖matrixA f s - matrixB f s‖ ^ 2 = variance f s := by
  have hu := Hamming.frame_unitary n hs
  have e := Comparison.sandwich hu hu (liftReal (coupling (field f s) (trialVector n s)))
  rw [norm_smul,Complex.norm_I,one_mul,Matrix.star_eq_conjTranspose] at e
  rw [subtract,conjugate,e,coupling_norm _ (trial_unit n hs)]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- The full entrywise Euclidean norm uses every row and column. -/
theorem frobenius_trace (M : Matrix V V ℂ) : (‖M‖ ^ 2 : ℝ) = (Mᴴ * M).trace.re := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def, Complex.conj_mul', Complex.re_sum, ← Complex.ofReal_pow,
    Complex.ofReal_re, Real.rpow_two]
  rw [Finset.sum_comm]

open scoped Matrix.Norms.Frobenius in
/-- In Frobenius norm both off-diagonal blocks contribute. -/
theorem frobenius (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖matrixA f s - matrixB f s‖ ^ 2 = 2 * variance f s := by
  rw [frobenius_trace,trace_difference f hs]
  simp

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
