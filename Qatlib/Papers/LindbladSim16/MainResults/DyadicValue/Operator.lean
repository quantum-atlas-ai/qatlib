/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.DyadicValue.Components
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Local

@[expose] public section

/-!
# Operator error at a specified digital precision
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.DyadicValue

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults

variable {D d n b l m : ℕ} {M x : ℝ} {z : ℂ}

/-- The deliberately dimension-dependent factor costs only a
linear number of precision bits for qubit addresses. -/
theorem coarse (A : Operator D) (hx : ∀ i j, ‖A i j‖ ≤ x) : ‖A‖ ≤ (D:ℝ)^2*x := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin D, ∑ _j : Fin D, x := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => (GateBound.single_bound i j _).trans (hx i j)
    _ = _ := by simp; ring

/-- Operator-norm error guaranteed by a full b-bit answer, including
all entries in the dimension bound. -/
theorem operator_error (h : 0 < M) (b : ℕ) (A : Operator D) :
    ‖matrix M b A - A‖ ≤ ((D:ℝ)^2*(2/2^b))*M := by
  refine (coarse _ (x:=2*step M b) (fun i j => distance h b (A i j))).trans_eq ?_
  rw [step]
  ring

end Qatlib.Papers.LindbladSim16.MainResults.DyadicValue
