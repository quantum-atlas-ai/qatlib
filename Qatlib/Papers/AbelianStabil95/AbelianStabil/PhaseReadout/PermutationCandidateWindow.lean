/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationCandidateBits
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationPhaseContinuedFraction
public import Qatlib.Concepts.Algebraic.Fourier.PeriodSampling.OrderRecovery.BoundedRationalOrderDecoder

@[expose] public section

/-!
# Rational semantics for the Boolean candidate window

[Kitaev1995], Theorem 1. On reduced representatives, the Boolean range
and cross-product tests are precisely the rational decoder's acceptance test.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.PeriodSampling.OrderRecovery

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Testing the bit registers of a reduced candidate is equivalent to
acceptance by the source rational decoder on the same phase grid. -/
theorem permutation_candidate_bit_window (n y : ℕ) (ys Ms Bs ps qs : List Bool)
    (hy : binomialBitValue ys = y) (hM : binomialBitValue Ms = permutationPhaseGridSize n)
    (hB : binomialBitValue Bs = 2^n) (hq : 0 < binomialBitValue qs)
    (hc : Nat.Coprime (binomialBitValue ps) (binomialBitValue qs)) :
    (permutationCandidateBitTest ys Ms Bs ps qs).1 = true ↔
      PermutationPhaseAccept n y ((binomialBitValue ps : ℚ) / binomialBitValue qs) := by
  let p := binomialBitValue ps
  let q := binomialBitValue qs
  let M := permutationPhaseGridSize n
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hdenZ := Rat.den_div_eq_of_coprime (a := (p : ℤ)) hqZ (by
    simpa only [Int.natAbs_natCast] using hc)
  have hden : ((p : ℚ) / q).den = q := by
    push_cast at hdenZ
    exact_mod_cast hdenZ
  rw [permutation_candidate_bit_test_iff, hy, hM, hB, PermutationPhaseAccept]
  change (0 < p ∧ p < q ∧ q ≤ 2^n ∧ p*M ≤ y*q+q ∧ y*q ≤ p*M+q) ↔
    (0 < (p : ℚ)/q ∧ (p : ℚ)/q < 1 ∧ ((p : ℚ)/q).den ≤ 2^n ∧
      |(y : ℚ)/M - (p : ℚ)/q| ≤ 1/(M : ℚ))
  rw [div_pos_iff_of_pos_right hqQ, div_lt_one hqQ, hden,
    boundedRational_window_iff _ _ _ _ (permutation_phase_grid_size_pos n) hq, abs_le]
  rw [Nat.cast_pos, Nat.cast_lt]
  have hL : p*M ≤ y*q+q ↔ -(q : ℤ) ≤ (y : ℤ)*q-(p : ℤ)*M := by
    rw [le_sub_iff_add_le, neg_add_le_iff_le_add, add_comm (q : ℤ) ((y : ℤ)*q)]
    exact_mod_cast (Iff.rfl : (p*M ≤ y*q+q) ↔ p*M ≤ y*q+q)
  have hR : y*q ≤ p*M+q ↔ (y : ℤ)*q-(p : ℤ)*M ≤ q := by
    rw [sub_le_iff_le_add, add_comm (q : ℤ)]
    exact_mod_cast (Iff.rfl : (y*q ≤ p*M+q) ↔ y*q ≤ p*M+q)
  rw [← hL, ← hR]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
