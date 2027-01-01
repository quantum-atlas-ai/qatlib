/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalDisplacement

@[expose] public section

/-!
# From a unit-scale block estimate to full-column accuracy

The whole clean input column is controlled in operator norm. The bound
also includes all leakage outside the clean frame.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.Execution.WorkspaceCP

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

private theorem rescale_error {A V : Matrix I I ℂ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ‖A - V‖ ≤ r) (hv : ‖V‖ ≤ 1) :
    ‖(((1+r : ℝ) : ℂ)⁻¹) • A - V‖ ≤ 2*r := by
  let c := ((1+r : ℝ) : ℂ)
  have hn : c ≠ 0 := by unfold c; exact_mod_cast (by positivity : (1+r : ℝ) ≠ 0)
  have he : c⁻¹ • A - V = c⁻¹ • ((A-V) - (r : ℂ) • V) := by
    have hc : V + (r : ℂ) • V = c • V := by
      unfold c
      rw [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
    rw [sub_sub,hc]
    rw [smul_sub,inv_smul_smul₀ hn]
  rw [he,norm_smul]
  have hc : ‖c⁻¹‖ ≤ 1 := by
    rw [norm_inv,show c = _ from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1+r)]
    exact inv_le_one_of_one_le₀ (by linarith)
  refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  linarith [mul_le_of_le_one_right hr hv]

/-- Normalizing the Taylor phase costs at most one more Taylor error. -/
theorem approximation_error {A : Matrix I I ℂ} (ha : A.IsHermitian) (hc : ‖A‖ ≤ 1)
    (t : ℝ) {n : ℕ} (hn : 0 < n) (hd : 2 * |t| ≤ (n : ℝ)+1) :
    ‖approximation A t n - HamiltonianEvolution A t‖ ≤ 2 * exponentialTaylorError t n :=
  rescale_error (exponentialTaylorError_nonneg _ _)
    (Signal.matrix_error A t hc hn hd)
    (l2_norm_unitary_le_one (hamiltonianEvolution_unitary ha _))

private theorem column_square {F : Matrix H I ℂ} {U : Matrix H H ℂ} {V : Matrix I I ℂ}
    (hf : IsIsometry F) (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (hv : V ∈ Matrix.unitaryGroup _ ℂ) :
    let D := U * F - F * V
    let E := V - compress F U F
    Dᴴ * D = Vᴴ * E + Eᴴ * V := by
  have h₁ : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu
  have h₂ : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hv
  have h₃ : Fᴴ * F = 1 := hf
  have h₄ : Uᴴ * (U * F) = F := by rw [← Matrix.mul_assoc,h₁,Matrix.one_mul]
  have h₅ : Fᴴ * (F * V) = V := by rw [← Matrix.mul_assoc,h₃,Matrix.one_mul]
  simp only [compress,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,
    h₄,h₅,h₃,h₂]
  abel

/-- For a unitary target, twice the error of the compressed block bounds
the square of the error of the complete initialized columns. -/
theorem clean_bound {F : Matrix H I ℂ} {U : Matrix H H ℂ} {V : Matrix I I ℂ}
    (hf : IsIsometry F) (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (hv : V ∈ Matrix.unitaryGroup _ ℂ) :
    ‖U * F - F * V‖ ^ 2 ≤ 2 * ‖compress F U F - V‖ := by
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,column_square hf hu hv,
    norm_sub_rev,two_mul]
  have h := l2_norm_unitary_le_one hv
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rwa [Matrix.l2_opNorm_conjTranspose]
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_right (norm_nonneg _) h

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
