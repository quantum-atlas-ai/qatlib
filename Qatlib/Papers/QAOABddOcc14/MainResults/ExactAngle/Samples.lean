/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Heights
public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Uniform bounds for the Hermite calculation

All sizes are expressed in one positive parameter L. For fixed endpoint
and frequency cap this parameter grows linearly in the chosen prime.
Bounds are stated on the unnormalized signed integers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open Polynomial

variable {M N p L d : ℕ}

/-- A common size parameter for the dense calculation. -/
def scale (M N p : ℕ) : ℕ :=
  2 + M + M*N^2 + height (kernel M N) + size (kernel M N) p + p

/-- All powers up to the chosen prime use a bounded number of digits.
The same induction bounds every partial coefficient convolution. -/
theorem powers_height (f : ℤ[X]) (hd : size f p + 1 ≤ L) (hf : height f ≤ L)
    {k : ℕ} (hk : k ≤ p) : height (f^k) ≤ L^(2*k) := by
  induction k with
  | zero => simp [height, coeff_one]
  | succ k ih =>
    have hq : (f^k * f).natDegree ≤ size f p := by
      rw [← pow_succ, natDegree_pow, size]
      exact Nat.mul_le_mul hk (Nat.le_add_left _ _)
    rw [pow_succ]
    apply (mul_height _ _ hq).trans
    refine (Nat.mul_le_mul hd (Nat.mul_le_mul (ih (by omega)) hf)).trans ?_
    rw [show 2*(k+1) = 2*k+1+1 by omega, pow_succ, pow_succ, mul_comm L]

/-- The initial monomial only shifts the integer coefficient vector. -/
theorem aux_height (f : ℤ[X]) (hd : size f p + 1 ≤ L) (hf : height f ≤ L) :
    height (aux f p) ≤ L^(2*p) := by
  apply Finset.sup_le
  intro k _
  change ((aux f p).coeff k).natAbs ≤ _
  rw [aux,coeff_X_pow_mul']
  split
  · exact (coeff_size _ _).trans (powers_height f hd hf le_rfl)
  simp

/-- Height after evaluating all derivatives and summing them. -/
theorem total_height (f : ℤ[X]) (hd : size f p + 1 ≤ L) (hf : height f ≤ L)
    (hp : p ≤ L) :
    height (total f p) ≤ L^(3*L+1) := by
  rw [total, sumIDeriv_apply_of_le (aux_degree f p)]
  apply (partial_derivative_sum _ (aux_degree f p) (Finset.Subset.refl _)).trans
  have hl : 1 ≤ L := by omega
  calc
    _ ≤ L * (L^(2*p) * L^L) := by
      apply Nat.mul_le_mul hd
      apply Nat.mul_le_mul (aux_height f hd hf)
      exact (Nat.pow_le_pow_left hd _).trans (Nat.pow_le_pow_right hl (by omega))
    _ ≤ _ := by rw [← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right hl (by omega)

/-- Height of each term of the two-step integer recurrence. -/
theorem power_height (hl : 1 ≤ L) (hj : M * N^2 ≤ L) {j : ℕ} (h : j ≤ N) (k : ℕ) :
    (power M j k).natAbs ≤ L^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [power]
  | one => simp [power]
  | more k ih _ =>
    rw [power, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast,
      Int.natAbs_pow, Int.natAbs_natCast]
    have h' : M * j^2 ≤ L := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans hj
    apply (Nat.mul_le_mul h' ih).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hl (by omega)

/-- Every partial evaluation uses at most d+1 products, including
multiplication by the common clearing factor. -/
theorem clear_height (q : ℤ[X]) (hq : height q ≤ L^(3*L+1))
    (hd : d+1 ≤ L) (hm : M ≤ L) (hn : M*N^2 ≤ L) {j : ℕ} (hj : j ≤ N)
    {s : Finset ℕ} (hs : s ⊆ Finset.range (d+1)) :
    (∑ k ∈ s, q.coeff k * (M : ℤ)^(d-k) * power M j k).natAbs ≤ L^(4*L+2) := by
  have hl : 1 ≤ L := by omega
  have h : s.card ≤ L := (Finset.card_le_card hs).trans (by simpa using hd)
  apply (sum_bound s _ (B := L^(4*L+1)) ?_).trans
  · exact (Nat.mul_le_mul_right _ h).trans (by rw [← pow_succ'])
  intro k hk
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp (hs hk))
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  apply (Nat.mul_le_mul (Nat.mul_le_mul ((coeff_size _ _).trans hq)
    (Nat.pow_le_pow_left hm _)) (power_height hl hn hj k)).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right hl (by omega)

/-- The numerator used by the integer comparison obeys the same bound. -/
theorem numerator_height (M N p : ℕ) {j : ℕ} (hj : j ≤ N) :
    let L := scale M N p
    (numerator M N p j).natAbs ≤ L^(4*L+2) := by
  unfold numerator clear
  apply clear_height _ _ _ _ _ hj (Finset.Subset.refl _)
  · apply total_height <;> unfold scale <;> omega
  all_goals unfold scale; omega

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
