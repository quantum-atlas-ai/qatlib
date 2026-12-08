/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.DualBounds

/-!
# Coefficient constraints of the two Toeplitz dual programs

[ChildsLee2008], §4, p. 5. Pairing an arbitrary symmetric multiplier with the
Toeplitz pencil gives linear inequalities on each upper diagonal when the
primal weights are nonnegative. For unrestricted signed weights the
coefficient equations are exact. Testing one free coefficient at a time
proves the necessity of every displayed dual constraint.
-/

public section
set_option autoImplicit false
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound
open Qatlib.Papers.AdversarySrch07.AdversarySdp

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

private def oneWeight (k i : ℕ) : ℝ := if i = k then 1 else 0

private theorem testCoefficient {n d : ℕ} (hd : d < n) (f : ℕ → ℝ) :
    oneWeight (n-d) n * f 0 +
      2 * ∑ i ∈ Finset.range (n-1), oneWeight (n-d) (i+1) * f (n-(i+1)) =
        if d = 0 then f 0 else 2*f d := by
  by_cases h : d = 0
  · subst d
    have hz (i : ℕ) (hi : i ∈ Finset.range (n-1)) : oneWeight (n-0) (i+1) * f (n-(i+1)) = 0 := by
      have := Finset.mem_range.mp hi
      simp [oneWeight, show i+1 ≠ n by omega]
    rw [Finset.sum_eq_zero hz]
    simp [oneWeight]
  · let k := n-d-1
    have hk : k < n-1 := by dsimp [k]; omega
    have ha : k+1 = n-d := by dsimp [k]; omega
    have hn : n ≠ n-d := by omega
    rw [Finset.sum_eq_single k]
    · simp [oneWeight, hn, ha, h, show n-(n-d) = d by omega]
    · intro i _ hi
      simp [oneWeight, show i+1 ≠ n-d by omega]
    · simp [hk]

private theorem testObjective {n d : ℕ} (hd : d < n) :
    objective n (oneWeight (n-d)) = if d=0 then 1 else 2 := by
  simpa [objective] using testCoefficient hd (fun _ => (1 : ℝ))

/-- In the nonnegative primal the linear part of the dual Lagrangian has nonpositive
slope in every feasible coefficient direction precisely when each upper diagonal
sum of the multiplier is at least one. -/
theorem nonnegative_dual_coefficients {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hs : M.IsSymm) :
    (∀ γ : ℕ → ℝ, (∀ i, 0 ≤ γ i) → objective n γ ≤ (toeplitz n γ * M).trace) ↔
      ∀ d < n, 1 ≤ diagSum M d := by
  constructor
  · intro h d hd
    have ha := h (oneWeight (n-d)) (fun i => by simp [oneWeight]; split_ifs <;> norm_num)
    rw [testObjective hd, trace_toeplitz_pairing n hn _ M hs, testCoefficient hd] at ha
    by_cases hz : d=0 <;> simp [hz] at ha ⊢ <;> linarith
  · intro h γ hγ
    rw [trace_toeplitz_pairing n hn _ M hs, objective]
    apply add_le_add
    · simpa using (mul_le_mul_of_nonneg_left (h 0 hn) (hγ n))
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum fun i hi => ?_
      have := Finset.mem_range.mp hi
      simpa using mul_le_mul_of_nonneg_left (h (n-(i+1)) (by omega)) (hγ (i+1))

/-- In the signed primal the dual linear pairing agrees with the objective on all
coefficient vectors exactly when every upper diagonal of the symmetric difference
of multipliers has sum one. -/
theorem signed_dual_coefficients {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hs : M.IsSymm) :
    (∀ γ : ℕ → ℝ, objective n γ = (toeplitz n γ * M).trace) ↔
      ∀ d < n, diagSum M d = 1 := by
  constructor
  · intro h d hd
    have ha := h (oneWeight (n-d))
    rw [testObjective hd, trace_toeplitz_pairing n hn _ M hs, testCoefficient hd] at ha
    by_cases hz : d=0 <;> simp [hz] at ha ⊢ <;> linarith
  · intro h γ
    rw [trace_toeplitz_pairing n hn _ M hs, objective, h 0 hn, mul_one]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h (n-(i+1)) (by omega), mul_one]

end Qatlib.Papers.AdversarySrch07.AdversarySdp
