/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.FrameSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The square of the deleted block in physical coordinates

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
variable {V : Type} [Fintype V] {A B : Matrix V V ℝ}


namespace Erasure

variable {v : V → ℝ}

/-- Squaring the coupling gives a sum of two orthogonal rank-one operators. -/
theorem square (L : Matrix V V ℝ) (hv : v ⬝ᵥ v = 1) :
    let r := defect L v
    coupling L v * coupling L v = vecMulVec r r + (r ⬝ᵥ r) • vecMulVec v v := by
  have ho := perpendicular L hv
  have hr : defect L v ⬝ᵥ v = 0 := by rw [dotProduct_comm,ho]
  have he : coupling L v = vecMulVec (defect L v) v + vecMulVec v (defect L v) := rfl
  rw [he]
  simp only [Matrix.add_mul,Matrix.mul_add,vecMulVec_mul_vecMulVec,ho,hr,hv,
    zero_smul,one_smul]
  ext i j
  simp only [Matrix.add_apply,vecMulVec_apply,Pi.zero_apply,Pi.smul_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

/-- The trace of the squared coupling equals twice the squared length of the defect. -/
theorem squared_trace (L : Matrix V V ℝ) (hv : v ⬝ᵥ v = 1) :
    (coupling L v * coupling L v).trace = 2 * (defect L v ⬝ᵥ defect L v) := by
  rw [square L hv, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec,
    Matrix.trace_vecMulVec,hv,smul_eq_mul]
  ring

/-- The square acts by one scalar on its range, also in the uncoupled case. -/
theorem fourth (L : Matrix V V ℝ) (hv : v ⬝ᵥ v = 1) :
    let K := coupling L v * coupling L v
    K * K = (defect L v ⬝ᵥ defect L v) • K := by
  have ho := perpendicular L hv
  have hr : defect L v ⬝ᵥ v = 0 := by rw [dotProduct_comm,ho]
  dsimp only
  rw [square L hv]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    vecMulVec_mul_vecMulVec,ho,hr,hv,zero_smul,one_smul]
  ext i j
  simp only [Matrix.add_apply,vecMulVec_apply,Pi.zero_apply,Pi.smul_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

/-- The physical residual has zero projection onto the chosen vector. The missing
parallel component gives a Pythagorean correction at any reference energy. -/
theorem pythagoras (L : Matrix V V ℝ) (hv : v ⬝ᵥ v = 1) (E : ℝ) :
    let r := L *ᵥ v - E • v
    defect L v ⬝ᵥ defect L v + (qform L v - E)^2 = r ⬝ᵥ r := by
  simp only [defect, qform,sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, smul_eq_mul,hv,dotProduct_comm (L *ᵥ v) v]
  ring

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
