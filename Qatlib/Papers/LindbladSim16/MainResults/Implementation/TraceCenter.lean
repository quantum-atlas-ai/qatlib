/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.TraceDefect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Center the transverse example and determine its spectral radius

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Foundations.PureStateMath.QubitPauli
variable {D m : ℕ} {δ : ℝ}


namespace ShortStep

/-- The true rate defect minus its scalar midpoint. -/
def centered : Operator 2 := transverse.driftᴴ * transverse.drift -
  (9/8 : ℂ) • (1 : Operator 2)

/-- Scalar radius of the centered example. -/
def radius := Real.sqrt 17 / 8

/-- Exact entries including the imaginary off-diagonal correction. -/
theorem centered_entries :
    centered = !![-1/8,-Complex.I/2;Complex.I/2,1/8] := by
  rw [centered,transverse.drift_gram,transverse_rate]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transverse,pauliX,projection,sq,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply]
  ring

/-- The centered part is Hermitian. -/
theorem centered_star : centeredᴴ = centered := by
  rw [centered,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_smul,conjTranspose_one]
  norm_num

/-- A quadratic certificate for the two possible centered eigenvalues. -/
theorem centered_square : centered * centered = (17/64 : ℂ) • (1 : Operator 2) := by
  rw [centered_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,div_eq_mul_inv] <;>
    ring_nf <;> norm_num [Complex.I_sq]

/-- The radius is positive and its square is rational. -/
theorem radius_data : 0 < radius ∧ radius^2 = 17/64 := by
  unfold radius
  constructor
  · positivity
  · rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num

/-- Exact norm of the non-scalar part of the true defect. -/
theorem centered_norm : ‖centered‖ = radius := by
  apply (sq_eq_sq₀ (norm_nonneg _) radius_data.1.le).mp
  rw [sq,←Matrix.l2_opNorm_conjTranspose_mul_self,centered_star,centered_square,
    norm_smul,norm_one,mul_one,radius_data.2]
  norm_num

end ShortStep

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
