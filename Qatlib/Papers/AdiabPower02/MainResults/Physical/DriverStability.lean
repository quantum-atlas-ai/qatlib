/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.DriverClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stability under a small terminal cost for both propagators

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Matrix.Norms.L2Operator
open Set Filter
variable {n r k b : ℕ} {T δ ε a s t : ℝ}


namespace Driver

variable {h f : Reg n → ℝ}

/-- Bound the full affine evolution at time one under a change of final cost. -/
theorem actual (h : Reg n → ℝ) (hf : ∀ x, |f x| ≤ 1/16) :
    ‖Gates.target h f 1 - Gates.target h 0 1‖ ≤ 1/16 := by
  have hb : ‖costHamiltonian f‖ ≤ 1/16 := by
    rw [costHamiltonian,Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun x =>
      by simpa only [Complex.norm_real,Real.norm_eq_abs] using hf x
  change ‖Comparison.run (Theorem1.adiabaticPath (initialHamiltonian h) (costHamiltonian f) 1) 1 -
    Comparison.run (Theorem1.adiabaticPath (initialHamiltonian h)
      (costHamiltonian 0) 1) 1‖ ≤ 1/16
  refine le_trans (Comparison.linear zero_le_one
    (Comparison.affine (self h) (Gates.self f) 1)
    (Comparison.affine (self h) (Gates.self 0) 1) (δ := 1/16) ?_) (by rw [one_mul])
  apply Eventually.of_forall
  intro t ht
  rw [Theorem1.adiabaticPath,Theorem1.adiabaticPath,add_sub_add_left_eq_sub,
    show costHamiltonian (0 : Reg n → ℝ) = 0 by simp [costHamiltonian],
    smul_zero,sub_zero,div_one,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hb

/-- A single small computational phase is close to identity. -/
theorem increment (hf : ∀ x, |f x| ≤ 1/16) (ht : 0 ≤ t) :
    ‖HamiltonianEvolution (costHamiltonian f) t - 1‖ ≤ t*(1/16) := by
  rw [costHamiltonian_evolution,← Matrix.diagonal_one,diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  change ‖NormedSpace.exp _ - (1:ℂ)‖ ≤ _
  rw [← Complex.exp_eq_exp_ℂ,show (-Complex.I * (t:ℂ)) * (f x:ℂ) =
      Complex.I * (↑(-(t*f x)) : ℂ) by push_cast; ring]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hf x) ht

/-- Each four-factor step is exactly unitary. -/
theorem step_unitary (h f : Reg n → ℝ) (r k : ℕ) :
    Gates.step h f 1 r k ∈ unitaryGroup (Reg n) ℂ := by
  let S := unitaryGroup (Reg n) ℂ
  exact S.mul_mem (hadamardN_unitary n) (S.mul_mem
    (hamiltonianEvolution_unitary (Gates.self h) _)
    (S.mul_mem (hadamardN_unitary n) (hamiltonianEvolution_unitary (Gates.self f) _)))

/-- Removing the last cost phase changes a single step by at most its own error. -/
theorem slice_error (h : Reg n → ℝ) (hf : ∀ x, |f x| ≤ 1/16)
    (hk : k < r) :
    ‖Gates.step h f 1 r k - Gates.step h 0 1 r k‖ ≤ 1/(r:ℝ)*(1/16) := by
  have hr : 0 < r := Nat.zero_lt_of_lt hk
  have ht : 0 ≤ Gates.rightTime 1 r k := by unfold Gates.rightTime; positivity
  have hl : Gates.rightTime 1 r k ≤ 1/r := by
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      (by exact_mod_cast (show k+1 ≤ r from hk)))
  rw [Gates.step,Gates.step,idle,← mul_sub,← mul_sub,← mul_sub,
    CStarRing.norm_coe_unitary_mul ⟨_,hadamardN_unitary n⟩,
    CStarRing.norm_coe_unitary_mul ⟨_,hamiltonianEvolution_unitary (Gates.self h) _⟩,
    CStarRing.norm_coe_unitary_mul ⟨_,hadamardN_unitary n⟩]
  exact (increment hf ht).trans (mul_le_mul_of_nonneg_right hl (by norm_num))

end Driver

end Qatlib.Papers.AdiabPower02.MainResults.Physical
