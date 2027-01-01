/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.SylvesterFit
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.LocalOverlap
public import Qatlib.Papers.QImagTime19.MainResults.FitDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Solving the real QITE fit on the full quantum state

For an arbitrary purification of the input density, the matrix
Sylvester equation gives orthogonality to every Hermitian local
direction. This is the real least-squares objective of Eqs. (8)–(14)
of arXiv:1901.07653v3. A real multiple of the input vector arising
from normalization has no effect on the solution.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]

variable {ι E : Type} [Fintype ι] [Fintype E] [DecidableEq E]

/-- Linear map from an operator on the chosen sites to its action
on the full input. -/
def applied (e : ι ≃ E × D) (ψ : State ι) : Matrix D D ℂ →ₗ[ℂ] State ι where
  toFun A := act (lift e A) ψ
  map_add' A B := by
    have h : lift e (A+B) = lift e A + lift e B := by
      ext i j
      simp only [lift, Matrix.of_apply, Matrix.add_apply]
      split <;> simp
    rw [h, act, Matrix.add_mulVec, map_add]
    rfl
  map_smul' z A := by
    have h : lift e (z • A) = z • lift e A := by
      ext i j
      simp only [lift, Matrix.of_apply, Matrix.smul_apply]
      split <;> simp
    rw [h, act, Matrix.smul_mulVec, map_smul]
    rfl

omit [Fintype E] [Fintype D] [DecidableEq D] in
@[simp] theorem applied_eq (e : ι ≃ E × D) (ψ : State ι) (A : Matrix D D ℂ) :
    applied e ψ A = act (lift e A) ψ := rfl

variable [DecidableEq ι]

private def insertionStar (e : ι ≃ E × D) : Matrix D D ℂ →⋆ₐ[ℂ] Matrix ι ι ℂ :=
  StarAlgHom.mk (AlgHom.ofLinearMap
    { toFun := lift e
      map_add' := fun X Y => map_add (insertion e) X Y
      map_smul' := by
        intro c X
        ext i j
        simp only [lift, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
        split <;> simp }
    (lift_one e) (fun X Y => (lift_mul e X Y).symm))
    fun A => (lift_adjoint e A).symm

/-- Tensoring with the identity is contractive in the operator norm. -/
theorem lift_norm (e : ι ≃ E × D) (A : Matrix D D ℂ) : ‖lift e A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (insertionStar e) A

/-- The local operator norm controls the global vector error. -/
theorem applied_norm (e : ι ≃ E × D) {ψ : State ι} (hψ : ‖ψ‖ = 1) (A : Matrix D D ℂ) :
    ‖applied e ψ A‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec (lift e A) ψ
  rw [hψ, mul_one] at h
  exact h.trans (lift_norm e A)

omit [DecidableEq ι] [DecidableEq D] in
/-- A single local density matrix determines the inner product of two
operator images when the first operator is Hermitian. -/
theorem paired (e : ι ≃ E × D) (ψ : State ι) {B : Matrix D D ℂ}
    (hb : B.IsHermitian) (A : Matrix D D ℂ) :
    inner ℂ (applied e ψ B) (applied e ψ A) = (B * (A * density e ψ)).trace := by
  rw [applied_eq, applied_eq, FilterIdentity.move, lift_adjoint, hb.eq, ← act_mul, lift_mul,
    ← density_test, Matrix.mul_assoc]

omit [DecidableEq D] in
private theorem normal_trace {ρ B A Y : Matrix D D ℂ}
    (hr : ρ.IsHermitian) (hb : B.IsHermitian) (ha : A.IsHermitian) (hy : Y.IsHermitian)
    (h : A * ρ + ρ * A = Complex.I • (Y * ρ - ρ * Y)) :
    (B * (A * ρ)).trace.re = -(B * (Y * ρ)).trace.im := by
  have hs (X : Matrix D D ℂ) (hx : X.IsHermitian) :
      (B * (ρ * X)).trace = star (B * (X * ρ)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hr.eq, hx.eq, hb.eq, Matrix.trace_mul_comm]
  have he := congrArg (fun M => (B*M).trace.re) h
  simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_sub, Matrix.trace_sub, hs A ha, hs Y hy, smul_eq_mul,
    Complex.add_re, Complex.I_mul_re, Complex.star_def, Complex.conj_re, Complex.sub_im,
    Complex.conj_im] at he
  linarith

/-- The real tangent direction of a local Hermitian matrix, using
the sign `exp(−iτA)` of the main text. -/
def tangent (e : ι ≃ E × D) (ψ : State ι) (A : Matrix D D ℂ) : State ι :=
  (-Complex.I) • applied e ψ A

/-- Target in the real fit, with a parallel correction for normalization. -/
def change (e : ι ≃ E × D) (ψ : State ι) (Y : Matrix D D ℂ) (r : ℝ) : State ι :=
  (r : ℂ) • ψ + applied e ψ Y

omit [DecidableEq ι] in
/-- The fitted residual is orthogonal to every allowed infinitesimal
direction, for every purification of the given input density. -/
theorem stationary (e : ι ≃ E × D) (ψ : State ι) {Y B : Matrix D D ℂ}
    (hy : Y.IsHermitian) (r : ℝ) (hb : B.IsHermitian) :
    inner ℝ (tangent e ψ B) (change e ψ Y r - tangent e ψ (solve (density e ψ) Y)) = 0 := by
  have hr : (density e ψ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  obtain ⟨ha, h, -⟩ := solve_spec hr hy
  have hs := normal_trace hr.1 hb ha hy h
  have hi : (inner ℂ (applied e ψ B) ψ).im = 0 :=
    FitDirection.generator_real (A := lift e B) (by rw [Matrix.IsHermitian, lift_adjoint, hb.eq]) ψ
  let z := change e ψ Y r - tangent e ψ (solve (density e ψ) Y)
  have hz : (inner ℂ (applied e ψ B) z).im = 0 := by
    dsimp only [z, change, tangent]
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      paired e ψ hb, paired e ψ hb]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_im, Complex.neg_re, Complex.I_re, Complex.I_im, hi, hs]
    ring
  have h₀ : -2 * (inner ℂ (applied e ψ B) z).im = 2 * inner ℝ (tangent e ψ B) z :=
    RealFit.rhs_direction (fun _ : Unit => lift e B) ψ z ()
  change inner ℝ (tangent e ψ B) z = 0
  linarith

omit [DecidableEq ι] in
/-- The selected Hermitian generator minimizes the full state residual
among all Hermitian operators on the same domain. -/
theorem tangent_minimum (e : ι ≃ E × D) (ψ : State ι) {Y B : Matrix D D ℂ}
    (hy : Y.IsHermitian) (r : ℝ) (hb : B.IsHermitian) :
    ‖change e ψ Y r - tangent e ψ (solve (density e ψ) Y)‖ ≤
      ‖change e ψ Y r - tangent e ψ B‖ := by
  let A := solve (density e ψ) Y
  let z := change e ψ Y r - tangent e ψ A
  have hr : (density e ψ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have ha : A.IsHermitian := (solve_spec hr hy).1
  have he : inner ℝ (tangent e ψ B - tangent e ψ A) z = 0 := by
    rw [inner_sub_left, stationary e ψ hy r hb, stationary e ψ hy r ha, sub_self]
  have hz : change e ψ Y r - tangent e ψ B = z - (tangent e ψ B - tangent e ψ A) := by
    dsimp only [z]
    abel
  rw [hz]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real z _, real_inner_comm _ z, he, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
