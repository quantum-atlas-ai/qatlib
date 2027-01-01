/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.DriverClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The measured operator error on one high driver eigenvalue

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

/-- A one-radian phase difference is bounded away from zero. -/
theorem radian : (23:ℝ)/24 ≤ ‖Complex.exp Complex.I - 1‖ := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one 1
  rw [Complex.ofReal_one,mul_one,Real.norm_eq_abs] at h
  rw [h]
  have hl := (abs_le.mp (Real.abs_sub_sin_le (1/2))).2
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hl
  exact le_trans (by linarith) (le_abs_self _)

/-- A driver entry of magnitude 2r turns the missing duration into a
one-radian error, independent of r. -/
theorem phase (hr : 0 < r) :
    (23:ℝ)/24 ≤ ‖NormedSpace.exp ((-Complex.I * ((1/2:ℝ):ℂ)) * ((2*r:ℝ):ℂ)) -
      NormedSpace.exp ((-Complex.I * ((1/2-1/(2*r):ℝ):ℂ)) * ((2*r:ℝ):ℂ))‖ := by
  have h1 : (-Complex.I * ((1/2:ℝ):ℂ)) * ((2*r:ℝ):ℂ) = Complex.I * ((-(r:ℝ)):ℂ) := by
    push_cast
    ring
  have h2 : (-Complex.I * ((1/2-1/(2*r):ℝ):ℂ)) * ((2*r:ℝ):ℂ) =
      Complex.I * ((-(r:ℝ)):ℂ) + Complex.I := by
    have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    field_simp
    ring
  rw [← Complex.exp_eq_exp_ℂ,h1,h2,Complex.exp_add,norm_sub_rev,← mul_sub_one,
    norm_mul,← Complex.ofReal_neg,Complex.norm_exp_I_mul_ofReal,one_mul]
  exact radian

/-- A diagonal entry witnesses a lower bound in the *operator* norm after
both Hadamard factors have been applied. -/
theorem witness (h : Reg n → ℝ) (s t : ℝ) (x : Reg n) :
    ‖NormedSpace.exp ((-Complex.I * (s:ℂ)) * (h x:ℂ)) -
      NormedSpace.exp ((-Complex.I * (t:ℂ)) * (h x:ℂ))‖ ≤
    ‖HamiltonianEvolution (initialHamiltonian h) s -
      HamiltonianEvolution (initialHamiltonian h) t‖ := by
  rw [walsh,walsh,← sub_mul,← mul_sub,
    CStarRing.norm_mul_coe_unitary _ ⟨_,hadamardN_unitary n⟩,
    CStarRing.norm_coe_unitary_mul ⟨_,hadamardN_unitary n⟩,
    costHamiltonian_evolution,costHamiltonian_evolution,diagonal_sub,Matrix.l2_opNorm_diagonal]
  exact norm_le_pi_norm (fun i : Reg n => NormedSpace.exp ((-Complex.I * (s:ℂ)) * (h i:ℂ)) -
    NormedSpace.exp ((-Complex.I * (t:ℂ)) * (h i:ℂ))) x

/-- This already obstructs right-endpoint sampling for the zero problem. -/
theorem obstruction (hr : 0 < r) {x : Reg n} (hx : h x = 2*r) :
    (23:ℝ)/24 ≤ ‖Gates.target h 0 1 - (adiabaticGateWord h 0 1 r r).prod‖ := by
  rw [exact_zero,full_word h hr]
  refine le_trans ?_ (witness h _ _ x)
  rw [hx]
  exact phase hr

end Driver

end Qatlib.Papers.AdiabPower02.MainResults.Physical
