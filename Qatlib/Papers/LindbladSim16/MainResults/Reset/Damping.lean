/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Iterate
public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupDirichlet
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Amplitude damping at the half-life

The source generator has one lowering jump. Its population difference
mode has eigenvalue −1. A trace-norm witness separates the initial
excitation from the maximally mixed state by one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Reset

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore

/-- The lowering matrix in Eq. (111). -/
def lower : Operator 2 := single 0 1 1

/-- The single-jump amplitude damping generator, padded by zero jumps. -/
def damping : GKSL 2 where
  ham := 0
  hamHermitian := Matrix.isHermitian_zero
  jumps j := if j = 0 then lower else 0

/-- The actual dissipator of the one-qubit model. -/
theorem damping_apply (X : Operator 2) :
    lindbladApply damping X =
      lower * X * lowerᴴ - (1/2:ℂ) • (lowerᴴ * lower * X + X * lowerᴴ * lower) := by
  rw [lindbladApply, Finset.sum_eq_single (0:Fin (2*2))]
  · simp [damping]
  · intro b _ hb
    simp [damping,hb]
  · simp

theorem ground : lindbladApply damping (blank 0) = (0:ℂ) • (blank 0) := by
  rw [damping_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blank,lower]

theorem difference : lindbladApply damping (blank 1 - blank 0) =
    (-1:ℂ) • (blank 1 - blank 0) := by
  rw [damping_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [blank,lower,Matrix.mul_apply,Fin.sum_univ_two]

/-- Population trajectory of the initially excited qubit. -/
theorem population {t : ℝ} (ht : 0 ≤ t) :
    lindbladSemigroup damping t (blank 1) =
    blank 0 + (Real.exp (-t):ℂ) • (blank 1-blank 0) := by
  have hh := lindbladSemigroup_eigenmode _ _ _ ground t
  have hz := lindbladSemigroup_eigenmode _ _ _ difference t
  rw [mul_zero,Complex.exp_zero,one_smul] at hh
  rw [mul_neg_one,← Complex.ofReal_neg,← Complex.ofReal_exp] at hz
  change lindbladSemigroupMap damping t ht _ = _
  conv_lhs => rw [show (blank 1 : Operator 2) = blank 0 + (blank 1 - blank 0) by abel, map_add]
  exact congrArg₂ (· + ·) hh hz

/-- At time log 2 the damped excitation is exactly maximally mixed. -/
theorem half_life :
    lindbladSemigroup damping (Real.log 2) (blank 1) = (1/2:ℂ) • (1 : Operator 2) := by
  rw [population (by positivity),Real.exp_neg,Real.exp_log (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [blank,Matrix.one_apply]

theorem excitation_norm : (blank (1 : Fin 2)).traceNorm = 1 := by
  have h := (blank_density (1 : Fin 2)).1.traceNorm_eq_trace
  rw [(blank_density _).2] at h
  exact congrArg Complex.re h

/-- Witness the trace norm using the sign of the diagonal difference. -/
theorem mixed_distance :
    1 ≤ (blank 1 - (1/2:ℂ) • (1 : Operator 2)).traceNorm := by
  let A : Operator 2 := !![-1,0;0,1]
  have hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change A * Aᴴ = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two]
  apply (Matrix.traceNorm_eq_max_re_tr_U _).2
  refine ⟨⟨A,?_⟩,?_⟩
  · have he : (fun i j : Fin 2 => Classical.propDecidable (i = j)) = instDecidableEqFin 2 :=
      Subsingleton.elim _ _
    rw [he]
    exact hA
  · change (A * (blank 1 - (1/2:ℂ) • (1 : Operator 2))).trace.re = 1
    have hp : A * (blank 1 - (1/2:ℂ) • (1 : Operator 2)) = (1/2:ℂ) • (1 : Operator 2) := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num [A,blank,Matrix.one_apply]
    rw [hp]
    norm_num [Matrix.trace,Fin.sum_univ_two]

end Qatlib.Papers.LindbladSim16.MainResults.Reset
