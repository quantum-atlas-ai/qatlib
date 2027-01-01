/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.TraceEigen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the printed norm equality for every positive step length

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

/-- Orthogonal projection onto the excited state. -/
theorem proj_square : projection ^ 2 = projection := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [projection,sq,Matrix.mul_apply,Fin.sum_univ_two]

/-- The diagonal projection has norm one. -/
theorem proj_norm : ‖projection‖ = 1 := by
  have h := norm_add_le ((1/2 : ℂ) • (1 : Operator 2)) ((1/2 : ℂ) • (-pauliZ))
  rw [←projection_pauli,norm_smul,norm_smul,norm_neg,norm_one,
    Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_unitary_eq_one QubitPauli.pauliZ_unitary] at h
  have hn := SparseLists.entry projection 1 1
  norm_num at h
  norm_num [projection] at hn
  exact le_antisymm h hn

/-- The printed norm is attained on the second coordinate. -/
theorem shown_norm :
    ‖transverse.ham ^ 2 + (1/4 : ℂ) • gram transverse.jump ^ 2‖ = 5/4 := by
  rw [transverse_rate,proj_square,show transverse.ham ^ 2 = 1 by rw [sq]; exact pauliX_sq]
  refine le_antisymm ?_ ?_
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_smul,proj_norm]
    norm_num
  · have h := SparseLists.entry ((1 : Operator 2) + (1/4 : ℂ) • projection) 1 1
    have he : ((1 : Operator 2) + (1/4 : ℂ) • projection) 1 1 = (5/4 : ℂ) := by
      norm_num [projection,Matrix.one_apply]
    rw [he] at h
    norm_num at h
    exact h

/-- Exact right-hand side of Equation (38). -/
theorem shown_value (ht : 0 ≤ δ) : displayed transverse δ = δ^2 * (5/4) := by
  rw [displayed_scale transverse ht,shown_norm]

/-- Equation (38) fails as an equality of norms, including at arbitrarily short steps. -/
theorem equation38 (ht : 0 < δ) : displayed transverse δ < actual transverse δ := by
  rw [true_value ht.le,shown_value ht.le]
  apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos ht)
  have hs : 1 < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith only [hs]

end ShortStep

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
