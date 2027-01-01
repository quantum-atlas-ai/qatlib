/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sensitivity.Circuit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Stability of the expected number of satisfied predicates

The initial superposition is a unit vector. A direct bound on its
Heisenberg readout avoids summing any coordinatewise errors over
the exponentially many strings.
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


open scoped InnerProductSpace

/-- A compression to the uniform product state is contractive. -/
theorem compression (A : Matrix (V → Bool) (V → Bool) ℂ) :
    ‖star (plus V) ⬝ᵥ (A *ᵥ plus V)‖ ≤ ‖A‖ := by
  let u := (EuclideanSpace.equiv (V → Bool) ℂ).symm (plus V)
  let v := (EuclideanSpace.equiv (V → Bool) ℂ).symm (A *ᵥ plus V)
  have hu : ‖u‖ = 1 := by
    have hi : ⟪u,u⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
      exact plus_unit
    have he := congrArg Complex.re hi
    rw [inner_self_eq_norm_sq_to_K] at he
    norm_cast at he
    change ‖u‖^2 = 1 at he
    nlinarith only [he,norm_nonneg u]
  have hv : ‖v‖ ≤ ‖A‖ * ‖u‖ := A.l2_opNorm_mulVec u
  have h : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm _ _
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm,hu,one_mul] at h
  rw [hu,mul_one] at hv
  exact h.trans hv

variable {U W : Matrix (V → Bool) (V → Bool) ℂ}

/-- Conjugating the cost operator costs at most twice its norm times the
operator distance of the circuits. -/
theorem conjugation (hu : U ∈ unitaryGroup (V → Bool) ℂ)
    (hw : W ∈ unitaryGroup (V → Bool) ℂ) (A : Matrix (V → Bool) (V → Bool) ℂ) :
    ‖Uᴴ * A * U - Wᴴ * A * W‖ ≤ 2 * ‖A‖ * ‖U - W‖ := by
  have h₁ : ‖Uᴴ * A - Wᴴ * A‖ ≤ ‖U - W‖ * ‖A‖ := by
    rw [← Matrix.sub_mul,← Matrix.conjTranspose_sub]
    exact (Matrix.l2_opNorm_mul _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
  have h₂ : ‖Wᴴ * A‖ ≤ ‖A‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one hw)
  refine (l2_norm_mul_sub_mul_le _ _ _ _).trans ?_
  calc
    _ ≤ ‖U - W‖ * ‖A‖ + ‖A‖ * ‖U - W‖ := add_le_add
      ((mul_le_of_le_one_right (norm_nonneg _) (l2_norm_unitary_le_one hu)).trans h₁)
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    _ = _ := by ring

/-- An explicit bound for the change in Eq. (7), with arbitrary real
angles and for every depth. -/
theorem mean_error (C : Clauses V I) (β γ β' γ' : Fin p → ℝ) :
    |C.mean β γ - C.mean β' γ'| ≤ 2 * Fintype.card I *
      ∑ i, (Fintype.card V * |β i - β' i| + Fintype.card I * |γ i - γ' i|) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,C.mean_eq,C.mean_eq,
    ← dotProduct_sub,← Matrix.sub_mulVec]
  refine (compression _).trans ((conjugation
    (circuit_unitary _ _ _) (circuit_unitary _ _ _) _).trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (driver_bound C) (by norm_num))
    (circuit_error C _ _ _ _) (norm_nonneg _) (by positivity)

end Sensitivity

end Qatlib.Papers.QAOAOrig14.MainResults
