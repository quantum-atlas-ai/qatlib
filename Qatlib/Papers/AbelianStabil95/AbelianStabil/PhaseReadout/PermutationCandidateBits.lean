/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Precision.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.Execution.Precision.FinitePrecision.ComputableInput.BitRational.Comparison

@[expose] public section

/-!
# Bit tests for continued fraction candidates

[Kitaev1995], Theorem 1. The phase-window acceptance check uses two
cross-products, two sums, and two comparisons. The remaining comparisons
check the positivity, properness, and denominator bound of a candidate.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Performs a non-strict comparison with both bit lists zero-padded to
their common maximum length. -/
def phaseBitLe (xs ys : List Bool) : Bool × ℕ :=
  binomialBitCompare (max xs.length ys.length) xs ys true

/-- The padded comparator tests the decoded natural values and charges
five Boolean gates per position. -/
theorem phase_bit_le_spec (xs ys : List Bool) :
    ((phaseBitLe xs ys).1 = true ↔ binomialBitValue xs ≤ binomialBitValue ys) ∧
      (phaseBitLe xs ys).2 = 5 * max xs.length ys.length := by
  have h := binomial_bit_compare _ xs ys true (le_max_left ..) (le_max_right ..)
  simpa only [phaseBitLe, Bool.toNat_true, Nat.add_le_add_iff_right] using h

/-- Performs a strict comparison on zero-padded bit lists. -/
def phaseBitLt (xs ys : List Bool) : Bool × ℕ :=
  binomialBitCompare (max xs.length ys.length) xs ys false

/-- The strict padded comparison tests the decoded natural values and
has the same Boolean gate count as non-strict comparison. -/
theorem phase_bit_lt_spec (xs ys : List Bool) :
    ((phaseBitLt xs ys).1 = true ↔ binomialBitValue xs < binomialBitValue ys) ∧
      (phaseBitLt xs ys).2 = 5 * max xs.length ys.length := by
  have h := binomial_bit_compare _ xs ys false (le_max_left ..) (le_max_right ..)
  simpa only [phaseBitLt, Bool.toNat_false, Nat.add_zero, Nat.lt_iff_add_one_le] using h

/-- Adds two bit lists using their maximum length as the input width. -/
def phaseBitAdd (xs ys : List Bool) : List Bool × ℕ :=
  binomialBitAdd (max xs.length ys.length) xs ys false

/-- The padded sum is exact, has one carry position, and charges five
Boolean gates per input position. -/
theorem phase_bit_add_spec (xs ys : List Bool) :
    binomialBitValue (phaseBitAdd xs ys).1 = binomialBitValue xs + binomialBitValue ys ∧
      (phaseBitAdd xs ys).1.length = max xs.length ys.length + 1 ∧
      (phaseBitAdd xs ys).2 = 5 * max xs.length ys.length := by
  have h := binomial_bit_add _ xs ys false (le_max_left ..) (le_max_right ..)
  simpa only [phaseBitAdd, Bool.toNat_false, Nat.add_zero] using h

/-- Tests a candidate numerator and denominator against the measured
numerator, grid size, and permitted denominator bound. The two window
comparisons check that the cross-products differ by at most the candidate
denominator. -/
def permutationCandidateBitTest (y M B p q : List Bool) : Bool × ℕ :=
  let x := binomialBitMul y q
  let z := binomialBitMul p M
  let xq := phaseBitAdd x.1 q
  let zq := phaseBitAdd z.1 q
  let positive := phaseBitLt [] p
  let proper := phaseBitLt p q
  let bound := phaseBitLe q B
  let lo := phaseBitLe z.1 xq.1
  let hi := phaseBitLe x.1 zq.1
  ((((positive.1 && proper.1) && bound.1) && lo.1) && hi.1,
    x.2 + z.2 + xq.2 + zq.2 + positive.2 + proper.2 + bound.2 + lo.2 + hi.2 + 4)

/-- The bit program checks the three range inequalities and the two
cross-product inequalities of the permutation phase candidate test. -/
theorem permutation_candidate_bit_test_iff (y M B p q : List Bool) :
    (permutationCandidateBitTest y M B p q).1 = true ↔
      0 < binomialBitValue p ∧ binomialBitValue p < binomialBitValue q ∧
        binomialBitValue q ≤ binomialBitValue B ∧
        binomialBitValue p * binomialBitValue M ≤
          binomialBitValue y * binomialBitValue q + binomialBitValue q ∧
        binomialBitValue y * binomialBitValue q ≤
          binomialBitValue p * binomialBitValue M + binomialBitValue q := by
  simp only [permutationCandidateBitTest, Bool.and_eq_true, phase_bit_lt_spec,
    phase_bit_le_spec, phase_bit_add_spec, binomial_bit_mul, binomialBitValue]
  tauto

/-- Inputs with at most `w` bits have a test cost of at most
`22*w^2 + 75*w + 14` Boolean gates. -/
theorem permutation_candidate_bit_test_cost (y M B p q : List Bool) (w : ℕ)
    (hy : y.length ≤ w) (hM : M.length ≤ w) (hB : B.length ≤ w)
    (hp : p.length ≤ w) (hq : q.length ≤ w) :
    (permutationCandidateBitTest y M B p q).2 ≤ 22*w^2+75*w+14 := by
  let x := binomialBitMul y q
  let z := binomialBitMul p M
  have hx : x.1.length ≤ 3*w := by
    have hh := (binomial_bit_mul y q).2.1
    dsimp only [x]
    omega
  have hz : z.1.length ≤ 3*w := by
    have hh := (binomial_bit_mul p M).2.1
    dsimp only [z]
    omega
  let xq := phaseBitAdd x.1 q
  let zq := phaseBitAdd z.1 q
  have hxk : max x.1.length q.length ≤ 3*w := max_le hx (by omega)
  have hzk : max z.1.length q.length ≤ 3*w := max_le hz (by omega)
  have hxq : xq.1.length ≤ 3*w+1 := by
    change (phaseBitAdd x.1 q).1.length ≤ _
    rw [(phase_bit_add_spec _ _).2.1]
    omega
  have hzq : zq.1.length ≤ 3*w+1 := by
    change (phaseBitAdd z.1 q).1.length ≤ _
    rw [(phase_bit_add_spec _ _).2.1]
    omega
  have hcrossX : max z.1.length xq.1.length ≤ 3*w+1 := max_le (by omega) hxq
  have hcrossZ : max x.1.length zq.1.length ≤ 3*w+1 := max_le (by omega) hzq
  have hpos : max ([] : List Bool).length p.length ≤ w := max_le (by simp) hp
  have hproper : max p.length q.length ≤ w := max_le hp hq
  have hcap : max q.length B.length ≤ w := max_le hq hB
  have hxg : x.2 ≤ 11*w^2 := by
    change (binomialBitMul y q).2 ≤ _
    rw [(binomial_bit_mul _ _).2.2]
    nlinarith only [Nat.pow_le_pow_left hy 2, Nat.mul_le_mul hy hq]
  have hzg : z.2 ≤ 11*w^2 := by
    change (binomialBitMul p M).2 ≤ _
    rw [(binomial_bit_mul _ _).2.2]
    nlinarith only [Nat.pow_le_pow_left hp 2, Nat.mul_le_mul hp hM]
  change x.2 + z.2 + xq.2 + zq.2 + (phaseBitLt [] p).2 + (phaseBitLt p q).2 +
    (phaseBitLe q B).2 + (phaseBitLe z.1 xq.1).2 + (phaseBitLe x.1 zq.1).2 + 4 ≤ _
  rw [(phase_bit_add_spec x.1 q).2.2, (phase_bit_add_spec z.1 q).2.2,
    (phase_bit_lt_spec [] p).2, (phase_bit_lt_spec p q).2, (phase_bit_le_spec q B).2,
    (phase_bit_le_spec z.1 xq.1).2, (phase_bit_le_spec x.1 zq.1).2]
  linarith only [hxg, hzg, hxk, hzk, hcrossX, hcrossZ, hpos, hproper, hcap]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
