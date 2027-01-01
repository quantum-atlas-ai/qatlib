/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Samples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bit bounds for the two signed outputs and their product

The denominator, the accumulated numerator and the comparison product
are actual integers. The displayed bit budget is quadratic in a scale
which is linear in the chosen prime at fixed endpoint and degree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open Polynomial

variable {ι : Type} [Fintype ι]

/-- The common denominator is bounded with no division needed. -/
theorem denominator_height (M N p : ℕ) :
    let L := scale M N p
    (denominator M N p).natAbs ≤ L^(4*L+1) := by
  let f := kernel M N
  let L := scale M N p
  have hl : 1 ≤ L := by unfold L scale; omega
  have hd : size f p + 1 ≤ L := by unfold L scale f; omega
  have hf : height f ≤ L := by unfold L scale f; omega
  have hp : p ≤ L := by unfold L scale; omega
  have hm : M ≤ L := by unfold L scale; omega
  change ((M : ℤ)^(size f p) * (total f p).eval 0).natAbs ≤ L^(4*L+1)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,← coeff_zero_eq_eval_zero]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hm _)
    ((coeff_size _ _).trans (total_height f hd hf hp))).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right hl (by omega)

/-- Every prefix of the weighted sum obeys the same bound, before
cancellation. -/
theorem combine_height (M N p : ℕ) (j : ι → ℕ) (a : ι → ℤ)
    (hj : ∀ i, j i ≤ N) (s : Finset ι) :
    let L := scale M N p
    (∑ i ∈ s, a i * numerator M N p (j i)).natAbs ≤ mass a * L^(4*L+2) := by
  let L := scale M N p
  have h : ∑ i ∈ s, (a i).natAbs ≤ mass a :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  rw [Finset.sum_mul]
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs, Nat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← Int.natCast_natAbs, Int.natAbs_mul]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (numerator_height M N p (hj i)))

/-- A word length that holds the magnitude of the comparison product. -/
def digits (L : ℕ) : ℕ := L * (8*L+4) + 1

/-- All exponents needed for the integer output fit within this bit length. -/
theorem digits_bound (L : ℕ) : L^(8*L+4) < 2^digits L := by
  have h := Nat.pow_le_pow_left (show L < 2^L from Nat.lt_two_pow_self).le (8*L+4)
  rw [← pow_mul] at h
  unfold digits
  apply h.trans_lt
  exact pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self _)

/-- The full comparison, with prime selected from the input, has
polynomially many bits at fixed M,N and threshold K. -/
theorem sign_bits (M N K : ℕ) (j : ι → ℕ) (a : ι → ℤ) (hj : ∀ i, j i ≤ N) :
    let p := nextPrime (K + mass a)
    let L := scale M N p
    (integerValue M N K j a).natAbs < 2^digits L := by
  let p := nextPrime (K + mass a)
  let L := scale M N p
  have h : mass a ≤ L := by
    have hp : K + mass a + 1 < p := (prime_bound _).2.1
    unfold L scale
    omega
  have hn : (combine M N p j a).natAbs ≤ L^(4*L+3) := by
    apply (combine_height M N p j a hj Finset.univ).trans
    exact (Nat.mul_le_mul_right _ h).trans (by rw [← pow_succ'])
  apply lt_of_le_of_lt _ (digits_bound L)
  rw [integerValue, Int.natAbs_mul]
  apply (Nat.mul_le_mul (denominator_height M N p) hn).trans
  change L^(4*L+1) * L^(4*L+3) ≤ L^(8*L+4)
  rw [← pow_add, show 4*L+1+(4*L+3)=8*L+4 by omega]

/-- Explicit monotonicity of the bit budget in any bound on the prime. -/
theorem scale_digits {p q : ℕ} (M N : ℕ) (h : p ≤ q) :
    digits (scale M N p) ≤ digits (scale M N q) := by
  have hs : scale M N p ≤ scale M N q := by
    unfold scale size
    gcongr
  unfold digits
  gcongr

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
