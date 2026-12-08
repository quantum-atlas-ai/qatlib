/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationBitDigits
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationBitPrefixes
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationCandidateScan
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Counted Boolean recovery of the permutation phase

[Kitaev1995], Theorem 1. Given the bits of a measured grid numerator,
the classical phase decoder performs counted Boolean quotient generation,
candidate evaluation, window tests, and selection, including both zero
endpoints. The gate counter describes a run of this classical program.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Selects the canonical zero output at both ends of the source grid.
The comparisons, two output multiplexers, and flag operations are counted. -/
def phaseBitFinish (w : ℕ) (y edge : List Bool) (s : PhaseScan) : PhaseScan :=
  let lo := phaseBitLe y [true]
  let hi := phaseBitLe edge y
  let zero := lo.1 || hi.1
  ⟨zero || s.found, phaseBitMux zero w [] s.numerator,
    phaseBitMux zero w [true] s.denominator, s.gates + lo.2 + hi.2 + 6*w + 2⟩

/-- The zero selection has the source wraparound semantics, and costs at
most `16*w+2` additional Boolean gates. -/
theorem phase_bit_finish_spec (w n y : ℕ) (ys edge : List Bool) (s : PhaseScan)
    (hw : 0 < w) (hY : binomialBitValue ys = y)
    (hE : binomialBitValue edge = permutationPhaseGridSize n - 1)
    (hy : ys.length ≤ w) (he : edge.length ≤ w)
    (hN : s.numerator.length ≤ w) (hD : s.denominator.length ≤ w) :
    (phaseBitFinish w ys edge s).read =
      (if y ≤ 1 ∨ permutationPhaseGridSize n ≤ y+1 then some 0 else s.read) ∧
      (phaseBitFinish w ys edge s).gates ≤ s.gates+16*w+2 := by
  have hone : ([true] : List Bool).length ≤ w := by
    change 1 ≤ w
    omega
  have hb : binomialBitValue [true] = 1 := by decide
  obtain ⟨hlo, hglo⟩ := phase_bit_le_spec ys [true]
  obtain ⟨hhi, hghi⟩ := phase_bit_le_spec edge ys
  rw [hY, hb] at hlo
  rw [hY, hE] at hhi
  let zero := (phaseBitLe ys [true]).1 || (phaseBitLe edge ys).1
  have hz : zero = true ↔ y ≤ 1 ∨ permutationPhaseGridSize n ≤ y + 1 := by
    change ((phaseBitLe ys [true]).1 || (phaseBitLe edge ys).1) = true ↔ _
    rw [Bool.or_eq_true, hlo, hhi]
    omega
  constructor
  · have hn := phase_bit_mux_value zero w [] s.numerator (by simp) hN
    have hd := phase_bit_mux_value zero w [true] s.denominator hone hD
    change (if zero || s.found then
      some ((binomialBitValue (phaseBitMux zero w [] s.numerator) : ℚ) /
        binomialBitValue (phaseBitMux zero w [true] s.denominator)) else none) = _
    rw [hn, hd]
    by_cases h : zero = true
    · simp [h, hz.mp h, binomialBitValue]
    · have hb0 : zero = false := Bool.eq_false_iff.mpr h
      have hno : ¬(y ≤ 1 ∨ permutationPhaseGridSize n ≤ y+1) := fun hyes => h (hz.mpr hyes)
      simp [hb0, hno, PhaseScan.read]
  · change s.gates + (phaseBitLe ys [true]).2 + (phaseBitLe edge ys).2 + 6*w + 2 ≤ _
    rw [hglo, hghi]
    have hloW : max ys.length ([true] : List Bool).length ≤ w := max_le hy hone
    have hhiW : max edge.length ys.length ≤ w := max_le he hy
    omega

/-- The counted decoder accepts the measured numerator as a little-endian
bit register. Grid sizes and range bounds are constants of the decoder. -/
def permutationPhaseBoolean (n : ℕ) (ys : List Bool) : PhaseScan :=
  let k := 2*n+2
  let f := 4*n+2
  let w := k*(f+1)
  let M := permutationPhaseGridSize n
  let ds := phaseBitDigits k f M.bits ys
  let cs := phaseBitPrefixes w ds.1
  let s := bitCandidateScan w ys M.bits (2^n : ℕ).bits cs.1
  let z := phaseBitFinish w ys (M-1).bits s
  { z with gates := z.gates + ds.2 + cs.2 }

/-- The measured phase-grid decoding program agrees with the exact rational
scan. Its complete Boolean arithmetic and selection count is bounded by
an explicit polynomial in `n`. The bound is for the Boolean program
with a measured numerator already supplied as bits. -/
theorem permutation_phase_boolean_spec (n : ℕ) (ys : List Bool)
    (hY : binomialBitValue ys < permutationPhaseGridSize n) (hy : ys.length ≤ 2*n+2) :
    let k := 2*n+2
    let f := 4*n+2
    let w := k*(f+1)
    let s := permutationPhaseBoolean n ys
    s.read = permutationPhaseCfDecode n (binomialBitValue ys) ∧
      s.gates ≤ f*(22*k^2+k) + (f+1)*f*(11*w^2+15*w) +
        (f+1)*(22*w^2+81*w+15) + 16*w+2 := by
  let y := binomialBitValue ys
  let k := 2*n+2
  let f := 4*n+2
  let w := k*(f+1)
  let M := permutationPhaseGridSize n
  let ds := phaseBitDigits k f M.bits ys
  let cs := phaseBitPrefixes w ds.1
  let s := bitCandidateScan w ys M.bits (2^n : ℕ).bits cs.1
  let z := phaseBitFinish w ys (M-1).bits s
  have hk : 0 < k := by dsimp [k]; omega
  have hkw : k ≤ w := by
    calc
      k = k*1 := (mul_one k).symm
      _ ≤ k*(f+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
  have hMw : M < 2^k := by
    unfold M permutationPhaseGridSize k
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hM : M.bits.length ≤ k := by simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hMw
  have hE : (M-1).bits.length ≤ k := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr ((Nat.sub_le _ _).trans_lt hMw)
  have hB : (2^n : ℕ).bits.length ≤ k := by
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) _)
    dsimp only [k]
    omega
  have hf : (euclidQuotients M y).length ≤ f := by
    have h := permutation_phase_candidate_count n y hY
    simp only [permutationPhaseCandidates, List.length_map, List.length_range] at h
    dsimp [f, M]
    omega
  have hdf : (euclidQuotients (binomialBitValue M.bits) (binomialBitValue ys)).length ≤ f := by
    rw [binomial_bit_value_bits]
    exact hf
  obtain ⟨hmap, hdw, hdg⟩ := phase_bit_digits_spec k f M.bits ys hM hy hdf
  change ds.1.map binomialBitValue = _ at hmap
  rw [binomial_bit_value_bits] at hmap
  have hl : ds.1.length ≤ f := by
    rw [← List.length_map (f := binomialBitValue), hmap]
    exact hf
  have hds (d : List Bool) (hd : d ∈ ds.1) :
      d.length ≤ w ∧ 0 < binomialBitValue d ∧ binomialBitValue d < 2^k := by
    have hm : binomialBitValue d ∈ euclidQuotients M y := by
      rw [← hmap]
      exact List.mem_map_of_mem hd
    obtain ⟨hp, hle⟩ := phase_euclid_digit_bound M y hY.le _ hm
    exact ⟨(hdw _ hd).trans hkw, hp, hle.trans_lt hMw⟩
  obtain ⟨hcs, hcp⟩ := phase_bit_prefix_spec w k ds.1 hk
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hl _)) hds
  change cs.1.map phasePairValue = _ at hcs
  have hdc : ds.1.length = (euclidQuotients M y).length := by
    simpa only [List.length_map] using congrArg List.length hmap
  have hs := bit_candidate_scan_correct w n y ys M.bits (2^n : ℕ).bits cs.1 rfl
    (binomial_bit_value_bits _) (binomial_bit_value_bits _) hcp
  change s.read = (cs.1.map phasePairValue).find? _ at hs
  rw [hcs, hmap, hdc] at hs
  have hpg := phase_bit_prefix_cost w ds.1 (fun d hd => (hds d hd).1)
  have hsc := bit_candidate_scan_cost w ys M.bits (2^n : ℕ).bits cs.1
    (hy.trans hkw) (hM.trans hkw) (hB.trans hkw) (fun c hc => ⟨(hcp c hc).1, (hcp c hc).2.1⟩)
  have hsg : s.gates ≤ (f+1)*(22*w^2+81*w+15) := by
    exact hsc.trans (Nat.mul_le_mul_right _ (by
      rw [phase_bit_prefix_count]
      omega))
  have hcg : cs.2 ≤ (f+1)*f*(11*w^2+15*w) :=
    hpg.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_right hl _) hl))
  obtain ⟨hN, hD⟩ := bit_candidate_scan_width w ys M.bits (2^n : ℕ).bits cs.1
  obtain ⟨hr, hzg⟩ := phase_bit_finish_spec w n y ys (M-1).bits s (hk.trans_le hkw)
    rfl (binomial_bit_value_bits _) (hy.trans hkw) (hE.trans hkw) hN hD
  change z.read = permutationPhaseCfDecode n y ∧ z.gates + ds.2 + cs.2 ≤ _
  refine ⟨?_, ?_⟩
  · simpa only [hs, permutationPhaseCfDecode, permutationPhaseCandidates, M] using hr
  · change ds.2 ≤ f*(22*k^2+k) at hdg
    change z.gates ≤ s.gates+16*w+2 at hzg
    change z.gates+ds.2+cs.2 ≤ f*(22*k^2+k)+(f+1)*f*(11*w^2+15*w)+(f+1)*(22*w^2+81*w+15)+16*w+2
    omega

/-- Within the source wrapped grid window, the output registers of the counted
decoder denote the exact rational phase. -/
theorem permutation_phase_boolean_recovers (n : ℕ) (ys : List Bool) (hn : 0 < n)
    (hy : ys.length ≤ 2*n+2) (hY : binomialBitValue ys < permutationPhaseGridSize n)
    (r : ℚ) (hr : 0 ≤ r) (hr1 : r < 1) (hd : r.den ≤ 2^n)
    (hw : ∃ m : ℤ, |(binomialBitValue ys : ℚ) / permutationPhaseGridSize n - r + m| ≤
      1 / (permutationPhaseGridSize n : ℚ)) :
    (permutationPhaseBoolean n ys).read = some r := by
  rw [(permutation_phase_boolean_spec n ys hY hy).1]
  exact permutation_phase_cf_decode_correct n _ hn hY r hr hr1 hd hw

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
