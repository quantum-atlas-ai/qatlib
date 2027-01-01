/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Exchange
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.IntegralComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator and Frobenius norms of the two deleted blocks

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

open scoped Matrix.Norms.L2Operator

omit [DecidableEq V] in
/-- Trace of the complexified positive square. -/
theorem trace_lift (L : Matrix V V ℝ) :
    (liftReal L * liftReal L).trace = ((L*L).trace : ℂ) := by
  rw [liftReal, ← Matrix.map_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.ofReal_sum]

omit [DecidableEq V] in
/-- The real coupling and its complexification are Hermitian even for arbitrary input. -/
theorem coupling_hermitian (L : Matrix V V ℝ) (v : V → ℝ) :
    (liftReal (coupling L v)).IsHermitian := by
  apply lift_hermitian
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [coupling, Matrix.of_apply,star_trivial]
  ring

/-- The square of a Hermitian matrix scales the operator norm quadratically. -/
theorem norm_square {D : Matrix V V ℂ} (h : D.IsHermitian) :
    ‖D * D‖ = ‖D‖ ^ 2 := by
  simpa only [h.eq,sq] using Matrix.l2_opNorm_conjTranspose_mul_self D

/-- If a Hermitian matrix has a fourth-power relation, its nonzero squared norm
is determined by that relation. The trace determines the remaining zero case. -/
theorem norm_from_square {D : Matrix V V ℂ} (h : D.IsHermitian)
    {q : ℝ} (hq : 0 ≤ q) (hc : (D*D).trace = 2*(q:ℂ))
    (hp : D*D*(D*D) = (q:ℂ) • (D*D)) : ‖D‖ ^ 2 = q := by
  rw [← norm_square h]
  by_cases h0 : D*D = 0
  · rw [h0, norm_zero]
    have hz : (q:ℂ) = 0 := by simpa [h0] using hc.symm
    exact (Complex.ofReal_eq_zero.mp hz).symm
  have hd : (D*D).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_mul,h.eq]
  have he := congrArg norm hp
  rw [norm_square hd,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq,sq] at he
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr h0) he

/-- The operator norm squared is the residual mass, with no factor of two. -/
theorem coupling_norm (L : Matrix V V ℝ) {v : V → ℝ} (hv : v ⬝ᵥ v = 1) :
    ‖liftReal (coupling L v)‖ ^ 2 = defect L v ⬝ᵥ defect L v := by
  refine norm_from_square (coupling_hermitian L v) (sq_mass _) ?_ ?_
  · rw [trace_lift,squared_trace L hv]
    simp
  · simp only [liftReal, ← Matrix.map_mul]
    rw [fourth L hv]
    ext i j
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_mul]

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
