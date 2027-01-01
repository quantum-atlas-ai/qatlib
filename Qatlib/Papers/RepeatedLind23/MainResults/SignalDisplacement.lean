/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalLaurent

@[expose] public section

/-!
# Matrix evaluation of the displaced phase

An identity for the walk and its adjoint transports the entire Taylor
polynomial through the physical embedding. Applying inverse walk powers
on the first branch removes the displacement exactly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Polynomial Matrix
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.Execution.WorkspaceCP

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- A unitary commutes with its Hermitian part. -/
theorem commute_part {W : Matrix H H ℂ} (hw : W ∈ Matrix.unitaryGroup _ ℂ) :
    Commute W (part W) := by
  have h : Commute W Wᴴ := by
    rw [Commute,SemiconjBy]
    have ha := Matrix.mem_unitaryGroup_iff.mp hw
    have hb := Matrix.mem_unitaryGroup_iff'.mp hw
    simpa only [Matrix.star_eq_conjTranspose] using ha.trans hb.symm
  exact ((Commute.refl W).add_right h).smul_right _

/-- Evaluating the cleared real coordinate at W gives W times its Hermitian part. -/
theorem cosine_matrix {W : Matrix H H ℂ} (hw : W ∈ Matrix.unitaryGroup _ ℂ) :
    aeval W cosine = W * part W := by
  have h : W * Wᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hw
  rw [cosine,map_mul,aeval_C,map_add,map_pow,aeval_X,map_one,Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul,Matrix.one_mul,part,Matrix.mul_smul,Matrix.mul_add,h,pow_two]

/-- Every power of the Hermitian part transports the corresponding power of A. -/
theorem transport_power {W : Matrix H H ℂ} {F : Matrix H I ℂ} {A : Matrix I I ℂ}
    (h : part W * F = F * A) (j : ℕ) : part W ^ j * F = F * A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,pow_succ,Matrix.mul_assoc]

/-- The unnormalized polynomial on the walk differs from the desired Taylor
matrix on the embedded input by exactly n forward powers. -/
theorem displaced_action {W : Matrix H H ℂ} {F : Matrix H I ℂ} {A : Matrix I I ℂ}
    (hw : W ∈ Matrix.unitaryGroup _ ℂ) (h : part W * F = F * A) (t : ℝ) (n : ℕ) :
    aeval W (displaced t n) * F =
      W ^ n * (F * aeval A (exponentialTaylorPolynomial t n)) := by
  simp only [displaced,exponentialTaylorPolynomial,map_sum,Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hpow : W ^ (n-j) * W ^ j = W ^ n := by
    rw [← pow_add,Nat.sub_add_cancel (Finset.mem_range.mp hj).le]
  rw [map_mul,aeval_C,map_mul,map_pow,aeval_X,map_pow,cosine_matrix hw,
    (commute_part hw).mul_pow,← Matrix.mul_assoc (W ^ (n-j)),hpow,aeval_monomial,
    Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,
    transport_power h,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_smul]

/-- The normalized Taylor matrix produced by the first branch after compensation. -/
def approximation (A : Matrix I I ℂ) (t : ℝ) (n : ℕ) :=
  (((1 + exponentialTaylorError t n : ℝ) : ℂ)⁻¹) •
    aeval A (exponentialTaylorPolynomial t n)

/-- The inverse powers cancel the displacement on the whole clean column. -/
theorem phase_action {W : Matrix H H ℂ} {F : Matrix H I ℂ} {A : Matrix I I ℂ}
    (hw : W ∈ Matrix.unitaryGroup _ ℂ) (h : part W * F = F * A) (t : ℝ) (n : ℕ) :
    (Wᴴ ^ n * aeval W (phase t n)) * F = F * approximation A t n := by
  have hh : Wᴴ ^ n * W ^ n = 1 := by
    rw [← Matrix.conjTranspose_pow]
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (pow_mem hw n)
  rw [Matrix.mul_assoc,phase,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,displaced_action hw h,
    Matrix.mul_smul,← Matrix.mul_assoc,hh,Matrix.one_mul,approximation,Matrix.mul_smul]

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
