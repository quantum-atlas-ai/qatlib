/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Digits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Intermediate signed registers in the dense computation

Polynomial products are computed one power at a time and each derivative
from its predecessor. Every bound includes prefixes of the corresponding
signed sums, so no cancellation assumption enters the register size.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open Polynomial

/-- All coefficients at one multiplication can be accumulated by
a triangular table of at most d+1 products per output coefficient. -/
theorem multiply_step (f : ℤ[X]) (k i : ℕ) :
    (f^(k+1)).coeff i =
      ∑ v ∈ Finset.antidiagonal i, (f^k).coeff v.1 * f.coeff v.2 := by
  rw [pow_succ, coeff_mul]

/-- A derivative table reads just one predecessor and multiplies by
the integer index. -/
theorem derivative_step (q : ℤ[X]) (k i : ℕ) :
    (derivative^[k+1] q).coeff i =
      (derivative^[k] q).coeff (i+1) * (i+1 : ℤ) := by
  rw [Function.iterate_succ_apply',coeff_derivative]

/-- At most d+1 derivative rows contribute to the accumulator. -/
theorem total_step (f : ℤ[X]) (p : ℕ) :
    total f p = ∑ k ∈ Finset.range (size f p + 1), derivative^[k] (aux f p) :=
  sumIDeriv_apply_of_le (aux_degree f p)

variable {M N p : ℕ}

/-- All partial products, including their individual terms, fit the
final comparison bit budget. -/
theorem convolution_bits (M N p : ℕ) {k i : ℕ} (hk : k < p)
    (hi : i ≤ size (kernel M N) p) {s : Finset (ℕ × ℕ)}
    (hs : s ⊆ Finset.antidiagonal i) :
    let f := kernel M N
    (∑ v ∈ s, (f^k).coeff v.1 * f.coeff v.2).natAbs < 2^digits (scale M N p) := by
  let L := scale M N p
  let f := kernel M N
  have hl : 1 ≤ L := by unfold L scale; omega
  have hp : p ≤ L := by unfold L scale; omega
  have hd : size f p + 1 ≤ L := by unfold L scale f; omega
  have hf : height f ≤ L := by unfold L scale f; omega
  have hu : i+1 ≤ L := (Nat.succ_le_succ hi).trans hd
  apply lt_of_le_of_lt _ (digits_bound L)
  apply (convolution (f^k) f hs).trans
  apply (Nat.mul_le_mul hu (Nat.mul_le_mul (powers_height f hd hf hk.le) hf)).trans
  rw [← pow_succ, ← pow_succ']
  exact Nat.pow_le_pow_right hl (by omega)

/-- Prefixes of the derivative sum fit the same bit budget. -/
theorem accumulator_bits (M N p : ℕ) {s : Finset ℕ}
    (hs : s ⊆ Finset.range (size (kernel M N) p + 1)) (i : ℕ) :
    let q := aux (kernel M N) p
    ((∑ k ∈ s, derivative^[k] q).coeff i).natAbs < 2^digits (scale M N p) := by
  let L := scale M N p
  let f := kernel M N
  have hl : 1 ≤ L := by unfold L scale; omega
  have hp : p ≤ L := by unfold L scale; omega
  have hd : size f p + 1 ≤ L := by unfold L scale f; omega
  have hf : height f ≤ L := by unfold L scale f; omega
  apply lt_of_le_of_lt _ (digits_bound L)
  apply (coeff_size _ _).trans
  apply (partial_derivative_sum _ (aux_degree f p) hs).trans
  have h := (Nat.pow_le_pow_left hd (size f p)).trans
    (Nat.pow_le_pow_right hl (show size f p ≤ L by omega))
  apply (Nat.mul_le_mul hd (Nat.mul_le_mul (aux_height f hd hf) h)).trans
  rw [← pow_add, ← pow_succ']
  exact Nat.pow_le_pow_right hl (by omega)

/-- The output of every step of cleared evaluation obeys the same bound. -/
theorem evaluation_bits (M N p : ℕ) {s : Finset ℕ}
    (hs : s ⊆ Finset.range (size (kernel M N) p + 1)) {j : ℕ} (hj : j ≤ N) :
    let f := kernel M N
    (∑ k ∈ s, (total f p).coeff k * (M : ℤ)^(size f p-k) * power M j k).natAbs <
      2^digits (scale M N p) := by
  let L := scale M N p
  let f := kernel M N
  have hl : 1 ≤ L := by unfold L scale; omega
  have h : height (total f p) ≤ L^(3*L+1) := by
    apply total_height <;> simp only [f, L, scale] <;> omega
  apply lt_of_le_of_lt _ (digits_bound L)
  refine (clear_height _ h ?_ ?_ ?_ hj hs).trans (Nat.pow_le_pow_right hl (by omega))
  all_goals unfold L scale; omega

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
