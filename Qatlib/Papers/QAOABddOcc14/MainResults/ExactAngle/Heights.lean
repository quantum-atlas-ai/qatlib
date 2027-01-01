/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Factorial
public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Size
public import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Dense arithmetic and coefficient heights

Every multiplication can be evaluated by the indicated finite
convolutions. The bounds on partial sums hold before cancellation and
therefore also apply to intermediate registers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open Polynomial

/-- A sum bound for signed integer accumulators, valid on any subset of
the prescribed terms. -/
theorem sum_bound {ι : Type} (s : Finset ι) (f : ι → ℤ) {B : ℕ}
    (h : ∀ i ∈ s, (f i).natAbs ≤ B) :
    (∑ i ∈ s, f i).natAbs ≤ s.card * B := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs, Nat.cast_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ s, (B : ℤ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr (h i hi)
    _ = _ := by simp

/-- The natural magnitude of every integer coefficient. -/
theorem coeff_size (p : ℤ[X]) (k : ℕ) : (p.coeff k).natAbs ≤ height p := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  exact coeff_le _ _

/-- At most n+1 products enter the nth coefficient. This estimate is
also valid for every partial convolution. -/
theorem convolution (p q : ℤ[X]) {n : ℕ} {s : Finset (ℕ × ℕ)}
    (hs : s ⊆ Finset.antidiagonal n) :
    (∑ v ∈ s, p.coeff v.1 * q.coeff v.2).natAbs ≤
      (n+1) * (height p * height q) := by
  have h : s.card ≤ n+1 := by
    simpa only [Finset.Nat.card_antidiagonal] using Finset.card_le_card hs
  refine le_trans (sum_bound s _ ?_) (Nat.mul_le_mul_right _ h)
  intro v _
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (coeff_size _ _) (coeff_size _ _)

/-- The full result has the corresponding degree-based height bound. -/
theorem mul_height (p q : ℤ[X]) {d : ℕ} (hd : (p*q).natDegree ≤ d) :
    height (p*q) ≤ (d+1) * (height p * height q) := by
  apply Finset.sup_le
  intro k hk
  have h := (le_natDegree_of_mem_supp k hk).trans hd
  change ((p*q).coeff k).natAbs ≤ _
  rw [coeff_mul]
  exact (convolution p q (Finset.Subset.refl _)).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))

/-- Differentiation of a dense polynomial only multiplies a coefficient
by its current index. -/
theorem derivative_height (q : ℤ[X]) {d : ℕ} (hd : q.natDegree ≤ d) :
    height (derivative q) ≤ height q * d := by
  apply Finset.sup_le
  intro k _
  change ((derivative q).coeff k).natAbs ≤ _
  rw [coeff_derivative]
  by_cases hk : k+1 ≤ d
  · rw [Int.natAbs_mul, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, Int.natAbs_natCast]
    exact Nat.mul_le_mul (coeff_size _ _) hk
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hk)),zero_mul]
  simp

/-- All successive derivatives in the Hermite evaluation fit a common
geometric bound, independently of coefficient cancellation. -/
theorem derivatives (q : ℤ[X]) {d : ℕ} (hd : q.natDegree ≤ d) (k : ℕ) :
    height (derivative^[k] q) ≤ height q * d^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ, ← mul_assoc]
    apply (derivative_height _ ((natDegree_iterate_derivative _ _).trans
      ((Nat.sub_le _ _).trans hd))).trans
    exact Nat.mul_le_mul_right _ ih

/-- Prefix bounds for the derivative accumulator. -/
theorem partial_derivative_sum (q : ℤ[X]) {d : ℕ} (hd : q.natDegree ≤ d)
    {s : Finset ℕ} (hs : s ⊆ Finset.range (d+1)) :
    height (∑ k ∈ s, derivative^[k] q) ≤ (d+1) * (height q * (d+1)^d) := by
  have h : s.card ≤ d+1 := by simpa using Finset.card_le_card hs
  apply Finset.sup_le
  intro i _
  change ((∑ k ∈ s, derivative^[k] q).coeff i).natAbs ≤ _
  rw [finsetSum_coeff]
  refine le_trans (sum_bound _ _ ?_) (Nat.mul_le_mul_right _ h)
  intro k hk
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp (hs hk))
  apply (coeff_size _ _).trans
  apply (derivatives q hd k).trans
  gcongr <;> omega

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
