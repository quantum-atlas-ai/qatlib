/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Two exact coefficient identities

The lower-order sum in [ElgartHagedorn2012SwitchAdiab, (II.4)] commutes
with the initial projection. This follows by taking one coefficient of
the formal power series identity B(B² − B) = (B² − B)B. No analytic
convergence of a series in inverse time is involved.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Hierarchy

open Finset PowerSeries

variable {A : Type*} [Ring A]

/-- The sum S at order n+1 of products with both coefficient indices positive. -/
def interiorSum (B : ℕ → A) (n : ℕ) : A :=
  ∑ i ∈ range n, B (i + 1) * B (n - i)

/-- Separate the two boundary terms in the Cauchy product at positive order. -/
theorem split (B : ℕ → A) (n : ℕ) :
    (∑ i ∈ range (n + 1 + 1), B i * B (n + 1 - i)) =
      interiorSum B n + B 0 * B (n + 1) + B (n + 1) * B 0 := by
  rw [sum_range_succ, sum_range_succ', Nat.sub_self, Nat.sub_zero]
  simp only [Nat.add_sub_add_right, interiorSum]

private theorem coeff_conv (B : ℕ → A) (k : ℕ) :
    coeff k (PowerSeries.mk B * PowerSeries.mk B - PowerSeries.mk B) =
      (∑ i ∈ range (k + 1), B i * B (k - i)) - B k := by
  rw [map_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]

/-- If the idempotence equations hold through order n, the positive-index
convolution at order n+1 commutes with the zeroth projection. -/
theorem commutes (B : ℕ → A) (n : ℕ)
    (h : ∀ k ≤ n, B k = ∑ i ∈ range (k + 1), B i * B (k - i)) :
    interiorSum B n * B 0 = B 0 * interiorSum B n := by
  let x := PowerSeries.mk B
  let y := x * x - x
  have hz (k : ℕ) (hk : k ≤ n) : coeff k y = 0 := by
    rw [show y = PowerSeries.mk B * PowerSeries.mk B - PowerSeries.mk B from rfl,
      coeff_conv, ← h k hk, sub_self]
  have hid : B 0 * B 0 = B 0 := by simpa using (h 0 (Nat.zero_le n)).symm
  have hxy : x * y = y * x := by unfold y; noncomm_ring
  have hleft : coeff (n + 1) (x * y) = B 0 * coeff (n + 1) y := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
    simp only [Nat.sub_zero]
    have h₀ : ∀ i ∈ range (n + 1), coeff (i + 1) x * coeff (n + 1 - (i + 1)) y = 0 := by
      intro i _
      rw [hz _ (by omega), mul_zero]
    rw [sum_eq_zero h₀, zero_add]
    exact congrArg (· * coeff (n + 1) y) (coeff_mk 0 B)
  have hright : coeff (n + 1) (y * x) = coeff (n + 1) y * B 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    simp only [Nat.sub_self]
    have h₀ : ∀ i ∈ range (n + 1), coeff i y * coeff (n + 1 - i) x = 0 := by
      intro i hi
      rw [hz _ (Nat.le_of_lt_succ (mem_range.mp hi)), zero_mul]
    rw [sum_eq_zero h₀, zero_add]
    exact congrArg (coeff (n + 1) y * ·) (coeff_mk 0 B)
  have ht := (hright.symm.trans (congrArg (coeff (n + 1)) hxy.symm)).trans hleft
  have hs : coeff (n + 1) y = interiorSum B n +
      (B 0 * B (n + 1) + B (n + 1) * B 0 - B (n + 1)) := by
    rw [show y = PowerSeries.mk B * PowerSeries.mk B - PowerSeries.mk B from rfl,
      coeff_conv, split]
    abel
  have hc : (B 0 * B (n + 1) + B (n + 1) * B 0 - B (n + 1)) * B 0 =
      B 0 * (B 0 * B (n + 1) + B (n + 1) * B 0 - B (n + 1)) := by
    rw [sub_mul, add_mul, mul_assoc (B (n + 1)), hid, mul_sub, mul_add,
      ← mul_assoc (B 0) (B 0), hid]
    noncomm_ring
  rw [hs, add_mul, mul_add, hc] at ht
  exact add_right_cancel ht

/-- The Hamiltonian commutator of S is obtained by differentiating the
Cauchy product one order earlier and removing the endpoint derivative terms. -/
theorem interior_commutator (H : A) (B V : ℕ → A) (n : ℕ)
    (h : ∀ i < n, H * B (i + 1) - B (i + 1) * H = V i) :
    H * interiorSum B n - interiorSum B n * H =
      (∑ i ∈ range (n + 1), (V i * B (n - i) + B i * V (n - i))) -
        B 0 * V n - V n * B 0 := by
  unfold interiorSum
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range n, (V i * B (n - i) + B (i + 1) * V (n - (i + 1))) := by
      refine sum_congr rfl fun i hi => ?_
      have hlt := mem_range.mp hi
      rw [← h i hlt, ← h (n - (i + 1)) (by omega), show n - (i + 1) + 1 = n - i by omega]
      noncomm_ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib,
        sum_range_succ (fun i => V i * B (n - i)),
        sum_range_succ' (fun i => B i * V (n - i)), Nat.sub_self, Nat.sub_zero]
      abel

end Qatlib.Papers.SwitchAdiab12.MainResults.Hierarchy
