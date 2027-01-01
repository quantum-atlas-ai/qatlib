/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiIteration.Run
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Initial Jacobi energy from a trace-norm bound
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiIteration

open Matrix
open scoped ComplexConjugate ComplexOrder
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy (error entry scan pairs embed block)

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {D : ℕ}

/-- The initial energy is bounded by the square of the trace norm.
The spectral identity is only used for the proof. -/
theorem initial_bound (X : Matrix I I ℂ) : error X ≤ X.traceNorm ^ 2 := by
  let M := Xᴴ * Xᴴᴴ
  have hp : M.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Xᴴ
  let f (i : I) := Real.sqrt (hp.1.eigenvalues i)
  have ht : X.traceNorm = ∑ i, f i := by
    rw [←RegisterAlignment.same_norm]
    rfl
  calc
    _ ≤ JacobiEnergy.mass X := by
      rw [←JacobiEnergy.split]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = M.trace.re := by simp [JacobiEnergy.mass,M]
    _ = ∑ i, (f i)^2 := by
      rw [hp.1.trace_eq_sum_eigenvalues,Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [f,Real.sq_sqrt (hp.eigenvalues_nonneg i)]
    _ ≤ _ := by
      rw [ht]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _

/-- Fixed trace bound certified by the noisy physical objective. -/
theorem initial_four {X : Matrix I I ℂ} (h : X.traceNorm ≤ 4) :
    error X ≤ 16 :=
  (initial_bound X).trans ((pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) h 2).trans_eq
    (by norm_num))

end Qatlib.Papers.QImagTime19.MainResults.JacobiIteration
