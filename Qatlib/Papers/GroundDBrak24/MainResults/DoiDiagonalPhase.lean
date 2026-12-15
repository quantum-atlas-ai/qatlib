/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The trailing diagonal phase in DB-DOI

Equation (20) is a strict vector identity only when the phase of the
reference basis entry equals one. Diagonality gives a global phase,
and a traceless two-level example refutes the printed sufficient condition.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroundDBrak24.MainResults

open Qatlib.Foundations.PureStateMath
open scoped Matrix

/-- The exact trailing evolution on a basis ket carries the phase from
its own diagonal entry, independently of the trace. -/
theorem doi_diagonal_phase {I : Type} [Fintype I] [DecidableEq I]
    (d : I → ℂ) (r : ℝ) (j : I) :
    (HamiltonianEvolution (Matrix.diagonal d) r).mulVec (Pi.single j 1) =
      Complex.exp (-(Complex.I * (r : ℂ)) * d j) • Pi.single j 1 := by
  classical
  have hdiag : HamiltonianEvolution (Matrix.diagonal d) r =
      Matrix.diagonal (fun i => Complex.exp ((-Complex.I * (r : ℂ)) * d i)) := by
    rw [HamiltonianEvolution, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext i
    simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]
  rw [hdiag]
  ext i
  by_cases h : i = j
  · subst i
    simp [Matrix.mulVec_diagonal, neg_mul]
  · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne h]

/-- Eq. (20)'s trace condition alone fails on the traceless Hermitian
diagonal with entries 1 and -1 at time π. -/
theorem doi_trace_counter :
    ∃ D : Matrix (Fin 2) (Fin 2) ℂ, D.IsHermitian ∧ Matrix.trace D = 0 ∧
      (HamiltonianEvolution D Real.pi).mulVec (Pi.single 0 1) ≠ Pi.single 0 1 := by
  let d : Fin 2 → ℂ := fun i => if i = 0 then 1 else -1
  refine ⟨Matrix.diagonal d, ?_, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · subst j
      by_cases h0 : i = 0 <;> simp [Matrix.conjTranspose_apply, d, h0]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  · simp [d, Matrix.trace_diagonal, Fin.sum_univ_two]
  · rw [doi_diagonal_phase]
    intro h
    have entry := congrFun h 0
    have e : -(Complex.I * (Real.pi : ℂ)) = -((Real.pi : ℂ) * Complex.I) := by rw [mul_comm]
    have hbad : (-1 : ℂ) = 1 := by
      simpa [d, e, Complex.exp_neg_pi_mul_I] using entry
    norm_num at hbad

end Qatlib.Papers.GroundDBrak24.MainResults
