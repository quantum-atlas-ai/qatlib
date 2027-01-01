/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Axis
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Projection error from one physical marginal

On a normalized register, the missing weight of the selected qubit
direction is exactly the squared norm of the discarded component.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} (i : Fin N) {u : State Bool}

/-- Testing the selected qubit in the joint state gives its actual
one-site quadratic form. -/
theorem ray_test (ψ : State (Bits N)) (u : State Bool) :
    inner ℂ ψ (act (wire i (ray u)) ψ) = inner ℂ u (act (qubit ψ i) u) := by
  have htest :
      ((ray u).submatrix (oneSite i) (oneSite i) * marginal {i} ψ).trace =
        inner ℂ ψ (act (wire i (ray u)) ψ) := by
    rw [marginal_eq]
    exact FilterIdentity.test ((splitSites {i}).trans (Equiv.prodComm _ _)) _ _
  let e := oneSite i
  have ht : (ray u * qubit ψ i).trace =
      ((ray u).submatrix e e * marginal {i} ψ).trace := by
    have hq : marginal {i} ψ = (qubit ψ i).submatrix e e := by
      ext
      simp [qubit,e]
    rw [hq,Matrix.submatrix_mul_equiv]
    exact (e.sum_comp (fun b => (ray u * qubit ψ i) b b)).symm
  rw [← htest, ← ht, Matrix.trace_mul_comm, ray,Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  rfl

theorem ray_square (hu : ‖u‖ = 1) : ray u * ray u = ray u := by
  have h : star (amp u) ⬝ᵥ amp u = 1 := by
    rw [dotProduct_comm]
    change inner ℂ u u = _
    rw [inner_self_eq_norm_sq_to_K,hu]
    norm_num
  rw [ray,Matrix.vecMulVec_mul,Matrix.vecMul_vecMulVec,h,one_smul]

theorem projected_norm (ψ : State (Bits N)) (hu : ‖u‖ = 1) :
    inner ℂ ψ (act (wire i (ray u)) ψ) = ((‖act (wire i (ray u)) ψ‖ ^ 2 : ℝ) : ℂ) := by
  have h := FilterIdentity.move (wire i (ray u)) ψ (act (wire i (ray u)) ψ)
  rw [inner_self_eq_norm_sq_to_K,← act_mul,← wire_adjoint,(ray_hermitian u).eq,← wire_mul,
    ray_square hu] at h
  rw [Complex.ofReal_pow]
  exact h.symm

theorem discarded {ψ : State (Bits N)} (hψ : ‖ψ‖ = 1) (hu : ‖u‖ = 1) :
    ‖ψ - act (wire i (ray u)) ψ‖ ^ 2 = 1 - (inner ℂ u (act (qubit ψ i) u)).re := by
  let y := act (wire i (ray u)) ψ
  have hh (x : State (Bits N)) : inner ℂ x x = ((‖x‖^2:ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  have h := congrArg Complex.re (hh (ψ-y))
  have hy : inner ℂ y ψ = inner ℂ ψ y := by
    rw [show y = act (wire i (ray u)) ψ from rfl,FilterIdentity.move,← wire_adjoint,
      (ray_hermitian u).eq]
  have hn : inner ℂ ψ y = ((‖y‖^2:ℝ) : ℂ) := projected_norm i ψ hu
  rw [inner_sub_right,inner_sub_left,inner_sub_left,hy,hh,hh,hn,hψ] at h
  rw [← ray_test,projected_norm i ψ hu]
  simp only [Complex.sub_re,Complex.ofReal_re,one_pow] at h ⊢
  change ‖ψ - y‖ ^ 2 = 1 - ‖y‖^2
  linarith only [h]

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
