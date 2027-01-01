/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sensitivity.Evolution

@[expose] public section

/-!
# The cost of changing any subset of angles

An additive bound in the 2p coordinates retains the sharp distinction
between varying one angle and rounding the whole vector.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError

namespace Sensitivity


variable {A B D E : Matrix (V → Bool) (V → Bool) ℂ}

/-- A telescoping estimate using only the two factors multiplied by
the respective error terms. -/
theorem product_error (hb : B ∈ unitaryGroup (V → Bool) ℂ)
    (hd : D ∈ unitaryGroup (V → Bool) ℂ) :
    ‖A * B - D * E‖ ≤ ‖A - D‖ + ‖B - E‖ := by
  refine (l2_norm_mul_sub_mul_le _ _ _ _).trans ?_
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (l2_norm_unitary_le_one hb))
    (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one hd))

variable (C : Clauses V I)

/-- Separate dependence of the two rotations in a single round. -/
theorem step_error (b g b' g' : ℝ) :
    ‖step b g C.cost - step b' g' C.cost‖ ≤
      Fintype.card V * |b - b'| + Fintype.card I * |g - g'| := by
  unfold step
  refine (product_error (evolve_unitary _ (driver_hermitian _))
    (evolve_unitary _ mixer_hermitian)).trans ?_
  exact add_le_add ((evolve_bound mixer_hermitian _ _).trans
    (mul_le_mul_of_nonneg_right mixer_bound (abs_nonneg _)))
    ((evolve_bound (driver_hermitian _) _ _).trans
      (mul_le_mul_of_nonneg_right (driver_bound C) (abs_nonneg _)))

/-- The global error is at most the sum of angle differences weighted
by the number of sites or clauses. There is no exponential in p or n. -/
theorem circuit_error (β γ β' γ' : Fin p → ℝ) :
    ‖circuit p β γ C.cost - circuit p β' γ' C.cost‖ ≤
      ∑ i, (Fintype.card V * |β i - β' i| + Fintype.card I * |γ i - γ' i|) := by
  induction p with
  | zero => simp [circuit]
  | succ p ih =>
    rw [circuit,circuit,Fin.sum_univ_succ,add_comm (_ + _ : ℝ)]
    refine (product_error (step_unitary _ _ _) (circuit_unitary _ _ _)).trans ?_
    exact add_le_add (ih _ _ _ _) (step_error C _ _ _ _)

end Sensitivity

end Qatlib.Papers.QAOAOrig14.MainResults
