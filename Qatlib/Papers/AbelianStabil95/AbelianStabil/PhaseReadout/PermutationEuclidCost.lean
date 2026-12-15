/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationPhaseContinuedFraction
public import Qatlib.Concepts.Execution.Precision.FinitePrecision.ComputableInput.BitRational.Division
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Boolean division in permutation phase recovery

[Kitaev1995], Theorem 1. The measured phase grid bounds the size of the
Euclidean remainder pairs. The verified bit-list division algorithm produces
the same quotients as the continued fraction scan, with an explicit division
gate count.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Computes the measured continued fraction digits by Boolean-list long
division and accumulates the divider's gate counter. -/
def bitPermutationEuclid : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, _, _ => ([], 0)
  | fuel+1, a, b =>
    if b = 0 then ([], 0)
    else
      let div := binomialBitDivmod b.bits a.bits
      let tail := bitPermutationEuclid fuel b (binomialBitValue div.remainder)
      (binomialBitValue div.quotient :: tail.1, div.gates + tail.2)

/-- Each Boolean division of the encoded pair gives the Euclidean quotient
and remainder used in the phase decoder. -/
private theorem bit_permutation_division_value (a b : ℕ) (hb : 0 < b) :
    binomialBitValue (binomialBitDivmod b.bits a.bits).quotient = a / b ∧
      binomialBitValue (binomialBitDivmod b.bits a.bits).remainder = a % b := by
  have hpos : 0 < binomialBitValue b.bits := by simpa only [binomial_bit_value_bits] using hb
  have h := binomial_bit_divmod b.bits a.bits hpos
  simpa only [binomial_bit_value_bits] using And.intro h.1 h.2.1

/-- With enough iterations the counted bit program gives the exact
Euclidean quotient list, including its zero termination. -/
theorem bit_permutation_euclid_correct (fuel a b : ℕ)
    (hl : (euclidQuotients a b).length ≤ fuel) :
    (bitPermutationEuclid fuel a b).1 = euclidQuotients a b := by
  induction fuel generalizing a b with
  | zero =>
    have he : euclidQuotients a b = [] := List.length_eq_zero_iff.mp (by omega)
    simp [bitPermutationEuclid, he]
  | succ fuel ih =>
    by_cases hb : b = 0
    · simp [hb, bitPermutationEuclid, euclidQuotients]
    have hb0 : 0 < b := Nat.pos_of_ne_zero hb
    obtain ⟨hq, hr⟩ := bit_permutation_division_value a b hb0
    rw [euclidQuotients_eq a b hb0] at hl ⊢
    have ht : (euclidQuotients b (a % b)).length ≤ fuel := by
      simp only [List.length_cons] at hl
      omega
    simp [bitPermutationEuclid, hb, hq, hr, ih b (a % b) ht]

/-- If both operands have at most `w` bits, the counted Boolean
division work is at most `22*w^2` per allowed Euclidean iteration. -/
theorem bit_permutation_euclid_division_work (fuel a b w : ℕ)
    (ha : a < 2^w) (hb : b < 2^w) :
    (bitPermutationEuclid fuel a b).2 ≤ fuel * (22*w^2) := by
  induction fuel generalizing a b with
  | zero => simp [bitPermutationEuclid]
  | succ fuel ih =>
    by_cases hb0 : b = 0
    · simp [hb0, bitPermutationEuclid]
    have hp : 0 < b := Nat.pos_of_ne_zero hb0
    obtain ⟨_, hr⟩ := bit_permutation_division_value a b hp
    have hmod : a % b < 2^w := (Nat.mod_lt _ hp).trans hb
    have hpos : 0 < binomialBitValue b.bits := by simpa only [binomial_bit_value_bits] using hp
    have hbound := (binomial_bit_divmod b.bits a.bits hpos).2.2.2.2.2
    have haW : a.bits.length ≤ w := by simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr ha
    have hbW : b.bits.length ≤ w := by simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hb
    have hdiv : (binomialBitDivmod b.bits a.bits).gates ≤ 22*w^2 := by
      calc
        _ ≤ 11*a.bits.length*(a.bits.length+b.bits.length) := hbound
        _ ≤ 11*w*(w+w) := Nat.mul_le_mul (Nat.mul_le_mul_left _ haW) (Nat.add_le_add haW hbW)
        _ = _ := by ring
    have ht := ih b (a % b) hb hmod
    simp only [bitPermutationEuclid, hb0, ite_false, hr]
    calc
      _ ≤ 22*w^2 + fuel*(22*w^2) := Nat.add_le_add hdiv ht
      _ = _ := by ring

/-- Executes the source scan with the counted Boolean quotient generator.
The second component counts the division gates used to generate its digits. -/
def permutationPhaseCfDecodeBitDivisions (n y : ℕ) : Option ℚ × ℕ :=
  if y ≤ 1 ∨ permutationPhaseGridSize n ≤ y+1 then (some 0, 0)
  else
    let d := bitPermutationEuclid (4*n+2) (permutationPhaseGridSize n) y
    let candidates := (List.range (d.1.length+1)).map fun k => cfValue (0 :: d.1.take k)
    (candidates.find? (fun r => decide (PermutationPhaseAccept n y r)), d.2)

/-- The counted scan agrees with the exact source decoder. The quotient
generation part uses at most `22*(2*n+2)^2*(4*n+2)` Boolean gates. -/
theorem permutation_phase_cf_bit_divisions (n y : ℕ) (hy : y < permutationPhaseGridSize n) :
    (permutationPhaseCfDecodeBitDivisions n y).1 = permutationPhaseCfDecode n y ∧
      (permutationPhaseCfDecodeBitDivisions n y).2 ≤ 22*(2*n+2)^2*(4*n+2) := by
  by_cases hz : y ≤ 1 ∨ permutationPhaseGridSize n ≤ y+1
  · simp [permutationPhaseCfDecodeBitDivisions, permutationPhaseCfDecode, hz]
  have hc := permutation_phase_candidate_count n y hy
  simp only [permutationPhaseCandidates, List.length_map, List.length_range] at hc
  have hd := bit_permutation_euclid_correct (4*n+2) (permutationPhaseGridSize n) y (by omega)
  have hMw : permutationPhaseGridSize n < 2^(2*n+2) := by
    unfold permutationPhaseGridSize
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hw := bit_permutation_euclid_division_work (4*n+2) (permutationPhaseGridSize n) y (2*n+2)
    hMw (hy.trans hMw)
  constructor
  · simp [permutationPhaseCfDecodeBitDivisions, permutationPhaseCfDecode, hz, hd, permutationPhaseCandidates]
  · simpa [permutationPhaseCfDecodeBitDivisions, hz, mul_comm] using hw

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
