/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Norms.OperatorErrors.UnitaryProducts.OperatorProductBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/-!
# State errors in finite evolutions

In the Hilbert-space vector norm, a sequence of contractive steps accumulates at most the
sum of the local residuals and the initial discrepancy. Two unitary evolutions that agree
outside specified bad components of the ideal states accumulate at most twice the sum of
the norms of those components. The states and operators can act on finite Euclidean or
countable square-summable configuration spaces. These estimates apply to supplied evolutions
and residuals and carry no machine-model or resource assertions.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Foundations.OperatorErrors.UnitaryProducts

section NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The error between a perturbed trajectory and an exact contractive trajectory is bounded
by their initial distance plus the norms of the local residuals. -/
theorem trajectory_error_le (A : ℕ → H →L[ℂ] H) (x y : ℕ → H) (n : ℕ) (ε : ℕ → ℝ)
    (hA : ∀ i < n, ‖A i‖ ≤ 1)
    (hx : ∀ i < n, ‖x (i + 1) - A i (x i)‖ ≤ ε i)
    (hy : ∀ i < n, y (i + 1) = A i (y i)) :
    ‖x n - y n‖ ≤ ‖x 0 - y 0‖ + ∑ i ∈ Finset.range n, ε i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hold := ih (fun i hi => hA i (Nat.lt_succ_of_lt hi))
      (fun i hi => hx i (Nat.lt_succ_of_lt hi)) (fun i hi => hy i (Nat.lt_succ_of_lt hi))
    have hstep : ‖A n (x n - y n)‖ ≤ ‖x n - y n‖ := calc
      _ ≤ ‖A n‖ * ‖x n - y n‖ := (A n).le_opNorm _
      _ ≤ 1 * ‖x n - y n‖ := mul_le_mul_of_nonneg_right (hA n (Nat.lt_succ_self n)) (norm_nonneg _)
      _ = _ := one_mul _
    have hsplit : x (n + 1) - y (n + 1) = x (n + 1) - A n (x n) + A n (x n - y n) := by
      rw [hy n (Nat.lt_succ_self n), map_sub, sub_add_sub_cancel]
    rw [hsplit, Finset.sum_range_succ, ← add_assoc, add_comm _ (ε n)]
    exact (norm_add_le _ _).trans (add_le_add (hx n (Nat.lt_succ_self n)) (hstep.trans hold))

end NormedSpace

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Under a fixed unitary step, a uniform residual `ε` contributes at most `n * ε` to the
distance from the exact `n`th power. Different initial vectors contribute their initial distance. -/
theorem unitary_power_trajectory_error_le {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (x : ℕ → H) (y₀ : H) (n : ℕ) {ε : ℝ}
    (hx : ∀ i < n, ‖x (i + 1) - U (x i)‖ ≤ ε) :
    ‖x n - (U ^ n) y₀‖ ≤ ‖x 0 - y₀‖ + (n : ℝ) * ε := by
  simpa using trajectory_error_le (fun _ => U) x (fun i => (U ^ i) y₀) n (fun _ => ε)
    (fun _ _ => norm_unitary_le_one hU) hx
    (fun i _ => by rw [pow_succ', mul_apply_eq_comp])

/-- If two unitaries agree on `x - b`, the error on `x` is at most twice the norm of `b`. -/
theorem norm_unitary_apply_sub_le_of_agree {U V : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (hV : V ∈ unitary (H →L[ℂ] H)) (x b : H)
    (h : U (x - b) = V (x - b)) : ‖U x - V x‖ ≤ 2 * ‖b‖ := by
  rw [map_sub, map_sub] at h
  have hdiff : U x - V x = U b - V b := sub_eq_sub_iff_sub_eq_sub.mp h
  rw [hdiff]
  calc
    _ ≤ ‖U b‖ + ‖V b‖ := norm_sub_le _ _
    _ = _ := by rw [U.norm_map_of_mem_unitary hU, V.norm_map_of_mem_unitary hV, two_mul]

/-- For two unitary trajectories with a common initial state, agreement on each ideal state
minus its bad component bounds the final error by twice the sum of the bad component norms. -/
theorem unitary_trajectory_error_le_of_agree (U V : ℕ → H →L[ℂ] H) (x y bad : ℕ → H) (n : ℕ)
    (hU : ∀ i < n, U i ∈ unitary (H →L[ℂ] H)) (hV : ∀ i < n, V i ∈ unitary (H →L[ℂ] H))
    (h₀ : x 0 = y 0) (hx : ∀ i < n, x (i + 1) = U i (x i))
    (hy : ∀ i < n, y (i + 1) = V i (y i))
    (hagree : ∀ i < n, U i (x i - bad i) = V i (x i - bad i)) :
    ‖x n - y n‖ ≤ ∑ i ∈ Finset.range n, 2 * ‖bad i‖ := by
  have h := trajectory_error_le V x y n (fun i => 2 * ‖bad i‖)
    (fun i hi => norm_unitary_le_one (hV i hi))
    (fun i hi => by
      rw [hx i hi]
      exact norm_unitary_apply_sub_le_of_agree (hU i hi) (hV i hi) _ _ (hagree i hi)) hy
  simpa only [h₀, sub_self, norm_zero, zero_add] using h

end HilbertSpace

end Qatlib.Foundations.OperatorErrors.UnitaryProducts
