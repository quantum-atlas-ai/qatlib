/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp

@[expose] public section

/-!
# The nonnegative ordered-search SDP at size one

The primal and dual programs in [ChildsLee2008], Section 4
([arXiv:0708.3396v1](https://arxiv.org/pdf/0708.3396v1)), have optimum one at size one.
The value agrees with the odd formula of Theorem 1. The primal prescription in
Section 5.2 at its endpoint instead has sole weight one half. Its matrix is
feasible and acts by one half on the vector specified in Equation (4).
-/

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open Qatlib.Papers.AdversarySrch07.AdversarySdp
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

noncomputable section

/-- At size one the Toeplitz matrix consists of the weight at index one. -/
theorem toeplitz_singleton (γ : ℕ → ℝ) :
    toeplitz 1 γ = γ 1 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
  simp [toeplitz]

/-- The operator norm of the size-one Toeplitz matrix is the absolute value of its entry. -/
theorem norm_toeplitz_singleton (γ : ℕ → ℝ) : ‖toeplitz 1 γ‖ = |γ 1| := by
  rw [toeplitz_singleton, norm_smul, norm_one, mul_one, Real.norm_eq_abs]

/-- The only term in the size-one primal objective is the weight at index one. -/
theorem objective_singleton (γ : ℕ → ℝ) : objective 1 γ = γ 1 := by
  simp [objective]

/-- The single diagonal constraint in (D) is the trace constraint. -/
theorem diagSum_zero_singleton (P : Matrix (Fin 1) (Fin 1) ℝ) : diagSum P 0 = P.trace := by
  simp [diagSum, Matrix.trace]

/-- Set the only weight used in the size-one primal to one. -/
def singletonPrimalWeights (i : ℕ) : ℝ := if i = 1 then 1 else 0

/-- An explicit size-one primal point is feasible and attains one. -/
theorem singleton_primal_certificate :
    (∀ i, 0 < i → i ≤ 1 → 0 ≤ singletonPrimalWeights i) ∧
      ‖toeplitz 1 singletonPrimalWeights‖ ≤ 1 ∧
      objective 1 singletonPrimalWeights = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _ _
    by_cases h : i = 1 <;> simp [singletonPrimalWeights, h]
  · simp [norm_toeplitz_singleton, singletonPrimalWeights]
  · simp [objective_singleton, singletonPrimalWeights]

/-- The size-one identity matrix is dual feasible and attains trace one. -/
theorem singleton_dual_certificate :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
      (∀ i < 1, 1 ≤ diagSum (1 : Matrix (Fin 1) (Fin 1) ℝ) i) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ).trace = 1 := by
  refine ⟨Matrix.PosSemidef.one, ?_, by simp⟩
  intro i hi
  have h : i = 0 := by omega
  rw [h, diagSum_zero_singleton]
  simp

/-- Every size-one primal point obeying the norm constraint has objective at most one. -/
theorem singleton_primal_value_le {γ : ℕ → ℝ} (hγ : ‖toeplitz 1 γ‖ ≤ 1) :
    objective 1 γ ≤ 1 := by
  rw [norm_toeplitz_singleton] at hγ
  exact (objective_singleton γ).le.trans (abs_le.mp hγ).2

/-- Every size-one dual point with the required diagonal sum has trace at least one. -/
theorem singleton_dual_value_ge {P : Matrix (Fin 1) (Fin 1) ℝ}
    (hP : ∀ i < 1, 1 ≤ diagSum P i) : 1 ≤ P.trace := by
  simpa only [diagSum_zero_singleton] using hP 0 (by decide)

/-- The odd value in Theorem 1 at its smallest size is one. -/
theorem singleton_odd_value_formula :
    2 * (∑ i ∈ Finset.range 0, xi i ^ 2) + xi 0 ^ 2 = 1 := by
  norm_num [xi_zero]

/-- The Section 5.2 prescription yields one half in the only relevant position. -/
theorem gammaOdd_zero_at_one : gammaOdd 0 1 = 1 / 2 := by
  norm_num [gammaOdd, AM, xi_zero]

/-- At the singleton the printed odd weights are feasible with norm and objective one half. -/
theorem gammaOdd_zero_primal :
    (∀ i, 0 < i → i ≤ 1 → 0 ≤ gammaOdd 0 i) ∧
      ‖toeplitz 1 (gammaOdd 0)‖ = 1 / 2 ∧
      objective 1 (gammaOdd 0) = 1 / 2 := by
  refine ⟨fun i _ _ => gammaOdd_nonneg 0 i, ?_, ?_⟩
  · rw [norm_toeplitz_singleton, gammaOdd_zero_at_one]
    norm_num
  · rw [objective_singleton, gammaOdd_zero_at_one]

/-- The printed odd Toeplitz matrix acts by one half on its size-one vector from Equation (4). -/
theorem gammaOdd_zero_mulVec_uOdd :
    (toeplitz 1 (gammaOdd 0)).mulVec (uOdd 0) = (1 / 2 : ℝ) • uOdd 0 := by
  rw [toeplitz_singleton, gammaOdd_zero_at_one, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The outer product of the printed odd vector still gives the optimal dual point at size one. -/
theorem outerVec_uOdd_zero : outerVec (uOdd 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  change outerVec (n := 1) (uOdd 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ)
  ext i j
  rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
  simp [outerVec, Matrix.vecMulVec_apply, uOdd, xi_zero]

end

end Qatlib.Papers.AdversarySrch07.AdversarySdp
