/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterIdentity

@[expose] public section

/-!
# An observable attaining the outside trace norm

The correlation estimate on p. 7 of arXiv:1901.07653v3 is stated for
observables. Testing against the Hermitian part of a maximizing
unitary suffices. We check the operator norm after the lift to
the original register, which is the norm used by Equation (24).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.OutsideTest

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterIdentity
open Qatlib.Papers.QImagTime19.MainResults.RegisterAlignment

universe u
variable {ι E D : Type u}

/-- The Hermitian part of a matrix. -/
def observable (A : Matrix E E ℂ) : Matrix E E ℂ := (1 / 2 : ℝ) • (A + Aᴴ)

/-- This operator is a genuine observable. -/
theorem hermitian (A : Matrix E E ℂ) : (observable A).IsHermitian := by
  rw [Matrix.IsHermitian, observable, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

variable [Fintype E]

/-- For a Hermitian matrix its real trace pairing is unchanged on
replacing the test by its Hermitian part. -/
theorem real_trace (A : Matrix E E ℂ) {X : Matrix E E ℂ} (hX : X.IsHermitian) :
    (observable A * X).trace.re = (A * X).trace.re := by
  have he : (Aᴴ * X).trace = star (A * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, Matrix.trace_mul_comm]
  rw [observable, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
    he, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

variable [eqE : DecidableEq E]

/-- A maximizing unitary using the specified equality instance. -/
theorem optimum (X : Matrix E E ℂ) :
    ∃ U : Matrix.unitaryGroup E ℂ, (U.val * X).trace.re = Matrix.traceNorm X := by
  rw [show eqE = (fun a b => Classical.propDecidable (a = b) : DecidableEq E) from
    Subsingleton.elim _ _]
  exact (Matrix.traceNorm_eq_max_re_tr_U X).1

variable [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Nonempty ι]

omit [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype D] in
/-- Lifting the Hermitian part is the same as taking it after lifting. -/
theorem lift_observable (e : ι ≃ E × D) (A : Matrix E E ℂ) :
    exterior e (observable A) = observable (exterior e A) := by
  unfold exterior
  rw [observable, observable, lift_adjoint]
  ext i j
  simp only [lift, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply]
  split <;> simp

/-- A Hermitian test of norm at most one on the whole register
attains the trace norm of the outside difference. -/
theorem witness (e : ι ≃ E × D) {X : Matrix E E ℂ} (hX : X.IsHermitian) :
    ∃ A : Matrix E E ℂ, A.IsHermitian ∧ (exterior e A).IsHermitian ∧
      ‖exterior e A‖ ≤ 1 ∧ (A * X).trace.re = MainResults.traceNorm X := by
  obtain ⟨U,hU⟩ := optimum X
  have hu : exterior e U.val ∈ Matrix.unitaryGroup ι ℂ :=
    lift_unitary (e.trans (Equiv.prodComm E D)) U.property
  refine ⟨observable U.val, hermitian _, ?_, ?_, ?_⟩
  · rw [lift_observable]
    exact hermitian _
  · rw [lift_observable, observable, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have h := norm_add_le (exterior e U.val) (exterior e U.val)ᴴ
    rw [Matrix.l2_opNorm_conjTranspose, CStarRing.norm_of_mem_unitary hu] at h
    linarith
  · rw [real_trace _ hX, hU, same_norm]

/-- The observable above suffices to bound the difference of two
arbitrary environment marginals. -/
theorem test_bound (e : ι ≃ E × D) (ψ φ : State ι) {δ : ℝ}
    (h : ∀ A : Matrix E E ℂ, A.IsHermitian → (exterior e A).IsHermitian →
      ‖exterior e A‖ ≤ 1 → ‖(A * (marginal e ψ - marginal e φ)).trace‖ ≤ δ) :
    traceDist (marginal e ψ) (marginal e φ) ≤ δ := by
  have hm (x : State ι) : (marginal e x).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self _
  obtain ⟨A,ha,hb,hc,he⟩ := witness e ((hm ψ).sub (hm φ))
  rw [traceDist, ← he]
  exact (Complex.re_le_norm _).trans (h A ha hb hc)

end Qatlib.Papers.QImagTime19.MainResults.OutsideTest
